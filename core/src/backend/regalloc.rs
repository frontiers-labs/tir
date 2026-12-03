use tir::attributes::AttributeRole;
use tir::{Context, Executable, OpId, Pass, PassError};
use tir_egglog::SeedValue;

use crate::analysis::cfg_analysis;
use crate::backend::{
    ControlFlow, InstrInfo, MemoryEffects, PhysReg, RegClassType, TargetMachine, phys_attr,
};

#[allow(dead_code)]
mod generated {
    include!(concat!(env!("OUT_DIR"), "/regalloc.rs"));
}

/// Architectural metadata for one register class.
#[derive(Debug, Clone)]
pub struct RegClassInfo {
    pub name: &'static str,
    /// The dialect whose TMDL description declares this class. Names the
    /// register-class type a value of this class carries (`!x86_64.GPR`).
    pub dialect: &'static str,
    /// The physical register file this class draws from — the root of its TMDL
    /// inheritance chain. Classes that share a file (e.g. AArch64 `GPR` and
    /// `GPRsp`, which differ only in whether encoding 31 is `xzr` or `sp`) name the
    /// same physical register at a given index, so the allocator treats their
    /// indices as aliases. A standalone class is its own file.
    pub file: &'static str,
    /// The file indices this class can encode, ascending. A class that views only
    /// part of its file (x86 `GPR32low`, whose REX-free encodings reach eax..edi)
    /// lists just those indices, and the allocator hands out nothing else.
    pub registers: &'static [u16],
    /// How many consecutive file indices one register of this class covers.
    /// 1 for ordinary classes; an RVV LMUL>1 group class covers 2/4/8 (e.g.
    /// `VRM2` index 8 is the architectural pair v8..v9).
    pub group_width: u16,
    /// Where this class's architectural view sits in its storage element and
    /// whether a write merges into it (see [`RegisterView`]).
    pub view: RegisterView,
    /// Renders one of this class's registers by encoding index, so a physical
    /// register prints as its assembly name wherever it appears.
    pub print_name: crate::backend::asm_desc::RegisterNamePrinter,
}

/// Two class records describe the same class when their architecture does; the
/// name printer is a rendering detail and is not compared.
impl PartialEq for RegClassInfo {
    fn eq(&self, other: &Self) -> bool {
        self.name == other.name
            && self.dialect == other.dialect
            && self.file == other.file
            && self.registers == other.registers
            && self.group_width == other.group_width
            && self.view == other.view
    }
}

impl Eq for RegClassInfo {}

/// The [`RegClassInfo::print_name`] of a class with no assembly names, used by
/// tests and by classes a target does not print.
pub fn no_register_name(_index: u16, _prefer_abi: bool) -> Option<String> {
    None
}

/// A handle to a register class: a pointer to its `'static` [`RegClassInfo`].
///
/// Register classes are per-dialect statics emitted by the TMDL backend — the
/// generated `RegClass::X.id()` and `register_info().classes` point at the same
/// table — so a class's identity is the identity of that pointer. Equality and
/// hashing are by pointer; ordering is by name so codegen that sorts physical
/// registers stays deterministic across builds. Derefs to [`RegClassInfo`], so a
/// its architectural properties read directly through the handle.
#[derive(Clone, Copy)]
pub struct RegClassId(&'static RegClassInfo);

impl RegClassId {
    pub const fn new(info: &'static RegClassInfo) -> Self {
        RegClassId(info)
    }

    pub fn info(self) -> &'static RegClassInfo {
        self.0
    }

    pub fn name(self) -> &'static str {
        self.0.name
    }

    /// The dialect this class belongs to (see [`RegClassInfo::dialect`]).
    pub fn dialect(self) -> &'static str {
        self.0.dialect
    }

    /// The physical register file this class draws from (see [`RegClassInfo::file`]).
    pub fn file(self) -> &'static str {
        self.0.file
    }

    /// Whether this class can encode file index `index` (see
    /// [`RegClassInfo::registers`]).
    pub fn contains(self, index: u16) -> bool {
        self.0.registers.contains(&index)
    }

    /// The span of file indices a register of this class at `index` covers: its
    /// file, start index, and group width (RVV LMUL>1 groups cover 2/4/8).
    pub fn span(self, index: u16) -> (&'static str, u16, u16) {
        (self.0.file, index, self.0.group_width.max(1))
    }

    /// Whether a register of this class at `index` overlaps `other` at
    /// `other_index`: same file and intersecting index spans. For width-1 classes
    /// this is file+index equality; a group register (RVV `VRM2` v8..v9) overlaps
    /// every register it covers, and aliasing classes over one file (`GPR`/`GPRsp`
    /// index 7) overlap at equal indices.
    pub fn overlaps(self, index: u16, other: RegClassId, other_index: u16) -> bool {
        let (fa, sa, wa) = self.span(index);
        let (fb, sb, wb) = other.span(other_index);
        fa == fb && sa < sb + wb && sb < sa + wa
    }
}

impl std::ops::Deref for RegClassId {
    type Target = RegClassInfo;
    fn deref(&self) -> &RegClassInfo {
        self.0
    }
}

impl PartialEq for RegClassId {
    fn eq(&self, other: &Self) -> bool {
        std::ptr::eq(self.0, other.0)
    }
}

impl Eq for RegClassId {}

impl std::hash::Hash for RegClassId {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        std::ptr::hash(self.0, state);
    }
}

impl PartialOrd for RegClassId {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for RegClassId {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.0.name.cmp(other.0.name)
    }
}

impl std::fmt::Debug for RegClassId {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "RegClassId({})", self.0.name)
    }
}

/// How a register class's architectural view maps onto its storage element.
/// `bit_offset` is where the view starts within the element (x86 high-byte `ah`
/// begins at bit 8); `merge` preserves the element's untouched bits on write
/// (x86 8/16-bit writes) rather than zero-extending the value across the whole
/// element (the default, matching x86 32-bit and AArch64 scalar-FP writes).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct RegisterView {
    pub bit_offset: u32,
    pub merge: bool,
}

/// The register file of a target: every allocatable (and reserved) register class,
/// keyed by the class name used in [`crate::attributes::RegisterAttr`] operands.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RegisterInfo {
    pub classes: &'static [RegClassInfo],
}

impl RegisterInfo {
    pub fn class(&self, name: &str) -> Option<RegClassId> {
        self.classes
            .iter()
            .find(|c| c.name == name)
            .map(RegClassId::new)
    }
}

type SeedBatch = Vec<(&'static str, Vec<SeedValue>)>;

/// Canonical physical-register table keyed by `(file, bit_offset, group_width, index)`.
#[derive(Default)]
struct PRegCatalog {
    keys: Vec<(&'static str, u32, u16, u16)>,
}

impl PRegCatalog {
    fn intern(&mut self, class: RegClassId, index: u16) -> i64 {
        let key = (
            class.file(),
            class.view.bit_offset,
            class.group_width.max(1),
            index,
        );
        if let Some(pos) = self.keys.iter().position(|k| *k == key) {
            return pos as i64;
        }
        let id = self.keys.len() as i64;
        self.keys.push(key);
        id
    }
}

fn overlaps_any(class: RegClassId, index: u16, regs: &[PhysReg]) -> bool {
    regs.iter()
        .any(|&(other, other_index)| class.overlaps(index, other, other_index))
}

fn overlaps_zero(class: RegClassId, index: u16, zeros: &[(&'static str, u16)]) -> bool {
    let file = class.file();
    let width = class.group_width.max(1);
    zeros
        .iter()
        .any(|&(zf, zi)| zf == file && index <= zi && zi < index + width)
}

#[derive(Default)]
struct SeedTables {
    rows: SeedBatch,
}

impl SeedTables {
    fn push(&mut self, table: &'static str, row: Vec<SeedValue>) {
        self.rows.push((table, row));
    }

    fn into_batch(self) -> SeedBatch {
        self.rows
    }
}

fn seed_classes(
    context: &Context,
    classes: &'static [RegClassInfo],
    reserved: &[PhysReg],
    callee_saved: &[PhysReg],
    hardwired_zero: &[(&'static str, u16)],
    catalog: &mut PRegCatalog,
    out: &mut SeedTables,
) {
    let mut emitted_units = Vec::new();
    for info in classes {
        let class = RegClassId::new(info);
        let ty = RegClassType::new(context, class);
        out.push(
            "ClassType",
            vec![
                SeedValue::int(i64::from(ty.number())),
                SeedValue::string(class.name()),
            ],
        );
        out.push(
            "ClassView",
            vec![
                SeedValue::string(class.name()),
                SeedValue::string(class.file()),
                SeedValue::int(i64::from(class.view.bit_offset)),
                SeedValue::int(i64::from(class.group_width.max(1))),
            ],
        );
        seed_class_members(
            context,
            class,
            reserved,
            callee_saved,
            hardwired_zero,
            catalog,
            &mut emitted_units,
            out,
        );
    }
}

#[allow(clippy::too_many_arguments)]
fn seed_class_members(
    context: &Context,
    class: RegClassId,
    reserved: &[PhysReg],
    callee_saved: &[PhysReg],
    hardwired_zero: &[(&'static str, u16)],
    catalog: &mut PRegCatalog,
    emitted_units: &mut Vec<i64>,
    out: &mut SeedTables,
) {
    let width = class.group_width.max(1);
    for &index in class.registers {
        let preg = catalog.intern(class, index);
        let attr = context.encode_attribute(phys_attr((class, index)));
        out.push(
            "ClassMember",
            vec![
                SeedValue::string(class.name()),
                SeedValue::int(i64::from(index)),
                SeedValue::int(preg),
            ],
        );
        out.push(
            "ClassRegAttr",
            vec![
                SeedValue::string(class.name()),
                SeedValue::int(preg),
                SeedValue::int(attr),
            ],
        );
        if !emitted_units.contains(&preg) {
            emitted_units.push(preg);
            if !overlaps_zero(class, index, hardwired_zero) {
                for off in 0..width {
                    out.push(
                        "PRegUnit",
                        vec![
                            SeedValue::int(preg),
                            SeedValue::string(class.file()),
                            SeedValue::int(i64::from(index + off)),
                        ],
                    );
                }
            }
        }
        if !overlaps_any(class, index, reserved) && !overlaps_zero(class, index, hardwired_zero) {
            let cost = if overlaps_any(class, index, callee_saved) {
                10
            } else {
                0
            };
            out.push(
                "AllocReg",
                vec![
                    SeedValue::string(class.name()),
                    SeedValue::int(preg),
                    SeedValue::int(cost),
                ],
            );
        }
    }
}

fn instruction_schemas<'a>(
    dialect: Option<&'a str>,
    instructions: &'a [&'static InstrInfo],
) -> impl Iterator<Item = (&'static crate::OpSchema, Option<&'static InstrInfo>)> + 'a {
    crate::schema::OP_SCHEMAS.iter().map(move |schema| {
        let info = dialect
            .filter(|&d| d == schema.dialect)
            .and_then(|_| instructions.iter().copied().find(|i| i.name == schema.name));
        (schema, info)
    })
}

fn seed_operand_slot_names(
    kind: tir::NativeIdentity,
    schema: &crate::OpSchema,
    out: &mut SeedTables,
) {
    for (slot, field) in schema.operands.iter().enumerate() {
        if field.variadic {
            break;
        }
        out.push(
            "OpSlotName",
            vec![
                SeedValue::native(kind),
                SeedValue::int(0),
                SeedValue::int(slot as i64),
                SeedValue::string(field.name),
            ],
        );
    }
}

fn seed_instructions(
    dialect: Option<&str>,
    instructions: &[&'static InstrInfo],
    catalog: &mut PRegCatalog,
    out: &mut SeedTables,
) {
    for (schema, info) in instruction_schemas(dialect, instructions) {
        let kind = (schema.declaration)();
        seed_operand_slot_names(kind, schema, out);
        if let Some(info) = info {
            seed_one_instruction(kind, schema, info, catalog, out);
        }
    }
}

pub(super) fn native_instruction_seeds(target: &dyn TargetMachine) -> SeedBatch {
    let dialect = target
        .register_info()
        .classes
        .first()
        .map(|class| class.dialect);
    let mut out = SeedTables::default();
    for (schema, info) in instruction_schemas(dialect, target.instruction_infos()) {
        let Some(info) = info.filter(|info| info.encode.is_some()) else {
            continue;
        };
        let kind = (schema.declaration)();
        out.push("Encodable", vec![SeedValue::native(kind)]);
        if target.native_branches().is_some()
            && let Some(format) = target.object_format()
            && (format.pc_rel_from_end)(info.name)
            && let Some(field) = info
                .encode
                .and_then(|encoding| encoding.shapes.first())
                .and_then(|shape| shape.patch.first())
        {
            out.push(
                "NativeBranchTarget",
                vec![SeedValue::native(kind), SeedValue::string(field.attr)],
            );
        }
        seed_operand_slot_names(kind, schema, &mut out);
        seed_instruction_attrs(kind, schema, info, &mut out);
    }
    let mut rows = out.into_batch();
    rows.retain(|(table, _)| *table != "OpTied");
    rows
}

fn seed_one_instruction(
    kind: tir::NativeIdentity,
    schema: &crate::OpSchema,
    info: &'static InstrInfo,
    catalog: &mut PRegCatalog,
    out: &mut SeedTables,
) {
    seed_instruction_attrs(kind, schema, info, out);
    seed_instruction_semantics(kind, schema, info, catalog, out);
}

fn seed_instruction_attrs(
    kind: tir::NativeIdentity,
    schema: &crate::OpSchema,
    info: &'static InstrInfo,
    out: &mut SeedTables,
) {
    let mut def_slot = 0i64;
    for &(name, role) in info.register_attrs {
        let is_def = matches!(role, AttributeRole::Def | AttributeRole::ReadWrite);
        let is_use = matches!(role, AttributeRole::Use | AttributeRole::ReadWrite);
        if is_def || is_use {
            out.push(
                "OpRegAttrRole",
                vec![
                    SeedValue::native(kind),
                    SeedValue::string(name),
                    SeedValue::int(i64::from(is_def)),
                    SeedValue::int(i64::from(is_use)),
                ],
            );
        }
        if is_def {
            out.push(
                "OpSlotName",
                vec![
                    SeedValue::native(kind),
                    SeedValue::int(1),
                    SeedValue::int(def_slot),
                    SeedValue::string(name),
                ],
            );
            if role == AttributeRole::ReadWrite {
                let tied_name = format!("{name}_tied");
                if let Some(use_slot) = schema
                    .operands
                    .iter()
                    .position(|f| f.name == tied_name || f.name == name)
                {
                    out.push(
                        "OpTied",
                        vec![
                            SeedValue::native(kind),
                            SeedValue::int(def_slot),
                            SeedValue::int(use_slot as i64),
                        ],
                    );
                    if schema.operands[use_slot].name != name {
                        out.push(
                            "OpSlotName",
                            vec![
                                SeedValue::native(kind),
                                SeedValue::int(0),
                                SeedValue::int(use_slot as i64),
                                SeedValue::string(name),
                            ],
                        );
                    }
                }
            }
            def_slot += 1;
        }
    }
}

fn seed_instruction_semantics(
    kind: tir::NativeIdentity,
    schema: &crate::OpSchema,
    info: &'static InstrInfo,
    catalog: &mut PRegCatalog,
    out: &mut SeedTables,
) {
    if let Some(copy) = info.copy {
        let def_pos = info
            .register_attrs
            .iter()
            .filter(|(_, role)| matches!(role, AttributeRole::Def | AttributeRole::ReadWrite))
            .position(|(name, _)| *name == copy.dst);
        let use_pos = schema.operands.iter().position(|f| f.name == copy.src);
        if let (Some(d), Some(u)) = (def_pos, use_pos) {
            out.push(
                "OpCopy",
                vec![
                    SeedValue::native(kind),
                    SeedValue::int(d as i64),
                    SeedValue::int(u as i64),
                ],
            );
        }
    }
    if info.effects == MemoryEffects::NONE
        && info.control_flow == ControlFlow::None
        && info.implicit_regs.is_empty()
    {
        out.push("OpRemat", vec![SeedValue::native(kind)]);
    }
    for implicit in info.implicit_regs {
        let preg = catalog.intern(implicit.class, implicit.index);
        if matches!(
            implicit.role,
            AttributeRole::Def | AttributeRole::Clobber | AttributeRole::ReadWrite
        ) {
            out.push(
                "OpImplicitClobber",
                vec![SeedValue::native(kind), SeedValue::int(preg)],
            );
        }
        if matches!(implicit.role, AttributeRole::Use | AttributeRole::ReadWrite) {
            out.push(
                "OpImplicitUse",
                vec![SeedValue::native(kind), SeedValue::int(preg)],
            );
        }
    }
}

#[derive(Clone, Default)]
pub struct RegisterAllocationPass {
    seeds: Option<SeedBatch>,
}

impl RegisterAllocationPass {
    pub fn new() -> Self {
        Self { seeds: None }
    }

    pub fn for_target(target: &dyn TargetMachine, context: &Context) -> Self {
        let info = target.register_info();
        let abi = target.abi();
        let mut reserved = abi.reserved.to_vec();
        if !reserved.contains(&abi.sp) {
            reserved.push(abi.sp);
        }
        let dialect = info.classes.first().map(|c| c.dialect);
        Self::from_parts(
            context,
            info.classes,
            &reserved,
            abi.callee_saved,
            target.hardwired_zero_registers(),
            dialect,
            target.instruction_infos(),
        )
    }

    pub fn from_parts(
        context: &Context,
        classes: &'static [RegClassInfo],
        reserved: &[PhysReg],
        callee_saved: &[PhysReg],
        hardwired_zero: &[(&'static str, u16)],
        dialect: Option<&str>,
        instructions: &[&'static InstrInfo],
    ) -> Self {
        let mut catalog = PRegCatalog::default();
        let mut out = SeedTables::default();
        seed_classes(
            context,
            classes,
            reserved,
            callee_saved,
            hardwired_zero,
            &mut catalog,
            &mut out,
        );
        seed_instructions(dialect, instructions, &mut catalog, &mut out);
        Self {
            seeds: Some(out.into_batch()),
        }
    }
}

crate::register_pass!(RegisterAllocationPass, "register-allocation");

impl Pass for RegisterAllocationPass {
    fn name(&self) -> &'static str {
        "register-allocation"
    }

    fn schedule(&self, root: OpId) -> Result<Executable, PassError> {
        let Some(seeds) = self.seeds.clone() else {
            return Err(PassError::InvalidRuleSet(
                "register-allocation requires target register metadata".into(),
            ));
        };
        Ok(generated::run()
            .with_analysis(cfg_analysis::cfg_loops_spec(
                cfg_analysis::OperationId::from_raw(root.number()),
            ))
            .seed_inputs(seeds))
    }
}
