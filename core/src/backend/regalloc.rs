use linkme::distributed_slice;
use tir::{CompiledPass, Context, OpId, Pass, PassError, SeedRow, SeedVal};

use crate::backend::target::AbiInstruction;
use crate::backend::{InstrInfo, PhysReg, RegClassType, TargetMachine, decode_phys_expr};
use crate::expr::ExprView;

/// Link-time registry of every target's static register class table.
#[distributed_slice]
pub static REG_CLASS_TABLES: [&'static [RegClassInfo]];

#[allow(dead_code)]
mod prep_generated {
    include!(concat!(env!("OUT_DIR"), "/regalloc_prep.rs"));
}

#[allow(dead_code)]
mod generated {
    include!(concat!(env!("OUT_DIR"), "/regalloc.rs"));
}

/// Architectural metadata for one register class.
#[derive(Debug, Clone)]
pub struct RegClassInfo {
    pub name: &'static str,
    /// The dialect whose TMDL description declares this class.
    pub dialect: &'static str,
    /// The physical register file this class draws from.
    pub file: &'static str,
    /// The file indices this class can encode, ascending.
    pub registers: &'static [u16],
    /// How many consecutive file indices one register of this class covers.
    pub group_width: u16,
    /// Where this class's architectural view sits in its storage element and
    /// whether a write merges into it.
    pub view: RegisterView,
    /// Renders one of this class's registers by encoding index.
    pub print_name: crate::backend::asm_desc::RegisterNamePrinter,
}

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

pub fn no_register_name(_index: u16, _prefer_abi: bool) -> Option<String> {
    None
}

/// A handle to a register class: a pointer to its `'static` [`RegClassInfo`].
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

    pub fn dialect(self) -> &'static str {
        self.0.dialect
    }

    pub fn file(self) -> &'static str {
        self.0.file
    }

    pub fn contains(self, index: u16) -> bool {
        self.0.registers.contains(&index)
    }

    pub fn span(self, index: u16) -> (&'static str, u16, u16) {
        (self.0.file, index, self.0.group_width.max(1))
    }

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
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct RegisterView {
    pub bit_offset: u32,
    pub merge: bool,
}

/// The register file of a target: every allocatable (and reserved) register class.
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

#[derive(Clone, Default)]
pub struct RegisterAllocationPass {
    configured: bool,
    classes: Vec<RegClassId>,
    reserved: Vec<PhysReg>,
    callee_saved: Vec<PhysReg>,
    hardwired_zero: Vec<(&'static str, u16)>,
    prep_seeds: Vec<SeedRow>,
    seeds: Vec<SeedRow>,
}

const SPILL_PREG_ID: u32 = 0;
const SPILL_COST: i64 = 1_000_000;

pub(crate) fn pick_scalar_class(
    is_fp: bool,
    bits: u32,
    scalars: &[(bool, u32, RegClassId)],
    fallback_classes: &[RegClassId],
) -> Option<RegClassId> {
    if let Some(&(_, _, cid)) = scalars.iter().find(|&&(fp, b, _)| fp == is_fp && b == bits) {
        return Some(cid);
    }
    if let Some(&(_, _, cid)) = scalars
        .iter()
        .filter(|&&(fp, b, _)| fp == is_fp && b >= bits)
        .min_by_key(|&&(_, b, _)| b)
    {
        return Some(cid);
    }
    if let Some(&(_, _, cid)) = scalars
        .iter()
        .filter(|&&(fp, _, _)| fp == is_fp)
        .max_by_key(|&&(_, b, _)| b)
    {
        return Some(cid);
    }
    fallback_classes.first().copied()
}

fn schema_slot(kind: crate::NativeIdentity, name: &str) -> u32 {
    crate::registry::schema_for_kind(kind)
        .and_then(|s| s.desc.operands.iter().position(|p| p.name == name))
        .unwrap_or(0) as u32
}

fn push_abi_instr_seeds(
    context: &Context,
    seeds: &mut Vec<SeedRow>,
    abi_instr: &AbiInstruction,
    kind_ctor: &'static str,
    phys_ctor: &'static str,
    int_ctor: &'static str,
    extra_int: Option<(&str, i64)>,
) {
    seeds.push(SeedRow::rel(kind_ctor, vec![SeedVal::Kind(abi_instr.kind)]));
    let Some(schema) = crate::registry::schema_for_kind(abi_instr.kind) else {
        return;
    };
    for (slot, p) in schema.desc.operands.iter().enumerate() {
        let s = slot as u32;
        if let Some((ek, ev)) = extra_int
            && p.name == ek
        {
            seeds.push(SeedRow::rel(
                int_ctor,
                vec![SeedVal::Nat(s), SeedVal::Int(ev)],
            ));
        } else if let Some(&(_, ev)) = abi_instr.operands.iter().find(|(k, _)| *k == p.name) {
            if let Some((cls, idx)) = decode_phys_expr(context, ev) {
                seeds.push(SeedRow::rel(
                    phys_ctor,
                    vec![
                        SeedVal::Nat(s),
                        SeedVal::Str(cls.dialect()),
                        SeedVal::Str(cls.name()),
                        SeedVal::Nat(u32::from(idx)),
                    ],
                ));
            } else if let ExprView::Int(n) = context.view().expr(ev) {
                seeds.push(SeedRow::rel(
                    int_ctor,
                    vec![SeedVal::Nat(s), SeedVal::Int(n)],
                ));
            }
        }
    }
}

fn build_regalloc_prep_seeds(
    classes: &[RegClassId],
    scalar_classes: &[(bool, u32, RegClassId)],
) -> Vec<SeedRow> {
    let mut seeds = Vec::new();
    for is_fp in [false, true] {
        for bits in [1u32, 8, 16, 32, 64, 128] {
            if let Some(cls) = pick_scalar_class(is_fp, bits, scalar_classes, classes) {
                seeds.push(SeedRow::rel(
                    "regalloc_prep::scalar_cls_name",
                    vec![
                        SeedVal::Nat(u32::from(is_fp)),
                        SeedVal::Nat(bits),
                        SeedVal::Str(cls.dialect()),
                        SeedVal::Str(cls.name()),
                    ],
                ));
            }
        }
    }
    seeds
}

fn build_regalloc_seeds(
    classes: &[RegClassId],
    reserved: &[PhysReg],
    callee_saved: &[PhysReg],
    scalar_classes: &[(bool, u32, RegClassId)],
    physical_mode: bool,
    target_and_ctx: Option<(&dyn TargetMachine, &Context)>,
) -> Vec<SeedRow> {
    let mut seeds = Vec::new();
    seeds.push(SeedRow::rel(
        "regalloc::regalloc_mode",
        vec![SeedVal::Nat(u32::from(physical_mode))],
    ));
    seeds.push(SeedRow::rel(
        "regalloc::spill_sentinel",
        vec![SeedVal::Nat(SPILL_PREG_ID)],
    ));
    for slot in 0..64u32 {
        seeds.push(SeedRow::rel(
            "regalloc::slot_int",
            vec![SeedVal::Nat(slot), SeedVal::Int(i64::from(slot))],
        ));
    }

    let mut span_list: Vec<(&'static str, u16, u16)> = Vec::new();
    let mut ensure_span = |p: PhysReg| -> u32 {
        let span = p.0.span(p.1);
        if let Some(pos) = span_list.iter().position(|&s| s == span) {
            return (pos + 1) as u32;
        }
        span_list.push(span);
        span_list.len() as u32
    };

    let mut seen_files: Vec<&'static str> = Vec::new();
    for (ci, &cls) in classes.iter().enumerate() {
        let cid = ci as u32;
        if !seen_files.contains(&cls.file()) {
            seen_files.push(cls.file());
            seeds.push(SeedRow::rel(
                "regalloc::alloc_file",
                vec![SeedVal::Str(cls.file())],
            ));
        }
        seeds.push(SeedRow::rel(
            "regalloc::cls_by_name",
            vec![SeedVal::Str(cls.name()), SeedVal::Nat(cid)],
        ));
        seeds.push(SeedRow::rel(
            "regalloc::cls_name_of",
            vec![SeedVal::Nat(cid), SeedVal::Str(cls.name())],
        ));
        for &r in cls.registers {
            let pid = ensure_span((cls, r));
            seeds.push(SeedRow::rel(
                "regalloc::cls_has_reg",
                vec![
                    SeedVal::Nat(cid),
                    SeedVal::Str(cls.file()),
                    SeedVal::Nat(u32::from(r)),
                    SeedVal::Nat(pid),
                ],
            ));
            seeds.push(SeedRow::rel(
                "regalloc::preg_lookup",
                vec![
                    SeedVal::Str(cls.name()),
                    SeedVal::Nat(u32::from(r)),
                    SeedVal::Nat(pid),
                ],
            ));
            seeds.push(SeedRow::rel(
                "regalloc::preg_info",
                vec![
                    SeedVal::Nat(cid),
                    SeedVal::Nat(pid),
                    SeedVal::Str(cls.dialect()),
                    SeedVal::Str(cls.name()),
                    SeedVal::Str(cls.file()),
                    SeedVal::Nat(u32::from(r)),
                ],
            ));
        }
    }
    for &p in reserved {
        ensure_span(p);
    }
    for &p in callee_saved {
        ensure_span(p);
    }
    if let Some((target, context)) = target_and_ctx
        && let Some(nc) = target.native_call(context)
    {
        ensure_span(nc.indirect.register);
    }

    for is_fp in [false, true] {
        for bits in [1u32, 8, 16, 32, 64, 128] {
            if let Some(cls) = pick_scalar_class(is_fp, bits, scalar_classes, classes)
                && let Some(cid) = classes.iter().position(|&c| c == cls)
            {
                seeds.push(SeedRow::rel(
                    "regalloc::scalar_cls",
                    vec![
                        SeedVal::Nat(u32::from(is_fp)),
                        SeedVal::Nat(bits),
                        SeedVal::Nat(cid as u32),
                    ],
                ));
            }
        }
    }

    for (ci, &cls) in classes.iter().enumerate() {
        let cid = ci as u32;
        seeds.push(SeedRow::rel(
            "regalloc::class_dom",
            vec![
                SeedVal::Nat(cid),
                SeedVal::Nat(SPILL_PREG_ID),
                SeedVal::Int(SPILL_COST),
            ],
        ));
        for &r in cls.registers {
            if reserved.iter().any(|&res| cls.overlaps(r, res.0, res.1)) {
                continue;
            }
            let is_cs = callee_saved.iter().any(|&cs| cls.overlaps(r, cs.0, cs.1));
            let cost = if is_cs { 10 } else { 1 };
            let span = cls.span(r);
            let pid = (span_list
                .iter()
                .position(|&s| s == span)
                .expect("class register span registered")
                + 1) as u32;
            seeds.push(SeedRow::rel(
                "regalloc::class_dom",
                vec![SeedVal::Nat(cid), SeedVal::Nat(pid), SeedVal::Int(cost)],
            ));
        }
    }

    for (i, &(fa, sa, wa)) in span_list.iter().enumerate() {
        let pid_a = (i as u32) + 1;
        for off in 0..wa {
            seeds.push(SeedRow::rel(
                "regalloc::preg_file_idx",
                vec![
                    SeedVal::Nat(pid_a),
                    SeedVal::Str(fa),
                    SeedVal::Nat(u32::from(sa + off)),
                ],
            ));
        }
        for (j, &(fb, sb, wb)) in span_list.iter().enumerate() {
            if fa == fb && sa < sb + wb && sb < sa + wa {
                seeds.push(SeedRow::rel(
                    "regalloc::val_conflict",
                    vec![SeedVal::Nat(pid_a), SeedVal::Nat((j as u32) + 1)],
                ));
            }
        }
    }

    if physical_mode && let Some((target, context)) = target_and_ctx {
        push_physical_abi_seeds(target, context, classes, &span_list, &mut seeds);
    }

    seeds
}

fn push_physical_abi_seeds(
    target: &dyn TargetMachine,
    context: &Context,
    classes: &[RegClassId],
    span_list: &[(&'static str, u16, u16)],
    seeds: &mut Vec<SeedRow>,
) {
    let abi = target.abi();
    let zero_regs = target.hardwired_zero_registers();
    for &cls in classes {
        if let Some(rc) = target.register_copy(cls) {
            let dst_slot = schema_slot(rc.kind, rc.destination);
            let src_slot = schema_slot(rc.kind, rc.source);
            seeds.push(SeedRow::rel(
                "regalloc::cls_copy",
                vec![
                    SeedVal::Str(cls.name()),
                    SeedVal::Kind(rc.kind),
                    SeedVal::Nat(dst_slot),
                    SeedVal::Nat(src_slot),
                ],
            ));
        }
    }

    if let Some(nc) = target.native_call(context) {
        let push_stack_delta = |seeds: &mut Vec<SeedRow>,
                                kind: crate::NativeIdentity,
                                k_ctor: &'static str,
                                sp_ctor: &'static str,
                                d_ctor: &'static str| {
            seeds.push(SeedRow::rel(k_ctor, vec![SeedVal::Kind(kind)]));
            if let Some(schema) = crate::registry::schema_for_kind(kind) {
                for (slot, p) in schema.desc.operands.iter().enumerate() {
                    let s = slot as u32;
                    if matches!(p.name, "dst" | "rd" | "rs1" | "rn") {
                        seeds.push(SeedRow::rel(
                            sp_ctor,
                            vec![
                                SeedVal::Nat(s),
                                SeedVal::Str(abi.sp.0.dialect()),
                                SeedVal::Str(abi.sp.0.name()),
                                SeedVal::Nat(u32::from(abi.sp.1)),
                            ],
                        ));
                    } else {
                        seeds.push(SeedRow::rel(d_ctor, vec![SeedVal::Nat(s)]));
                    }
                }
            }
        };
        push_stack_delta(
            seeds,
            nc.align_stack.kind,
            "regalloc::abi_stack_alloc",
            "regalloc::abi_stack_alloc_sp_slot",
            "regalloc::abi_stack_alloc_delta_slot",
        );
        push_stack_delta(
            seeds,
            nc.restore_stack.kind,
            "regalloc::abi_stack_restore",
            "regalloc::abi_stack_restore_sp_slot",
            "regalloc::abi_stack_restore_delta_slot",
        );

        let cslot = schema_slot(nc.call.kind, nc.call.symbol_operand);
        seeds.push(SeedRow::rel(
            "regalloc::abi_call",
            vec![SeedVal::Kind(nc.call.kind), SeedVal::Nat(cslot)],
        ));
        let islot = schema_slot(nc.indirect.kind, nc.indirect.target_operand);
        let tspan = nc.indirect.register.0.span(nc.indirect.register.1);
        let tpid = (span_list
            .iter()
            .position(|&x| x == tspan)
            .expect("indirect register registered") as u32)
            + 1;
        seeds.push(SeedRow::rel(
            "regalloc::abi_icall",
            vec![
                SeedVal::Kind(nc.indirect.kind),
                SeedVal::Nat(islot),
                SeedVal::Str(nc.indirect.register.0.dialect()),
                SeedVal::Str(nc.indirect.register.0.name()),
                SeedVal::Str(nc.indirect.register.0.file()),
                SeedVal::Nat(u32::from(nc.indirect.register.1)),
                SeedVal::Nat(tpid),
            ],
        ));
        if let Some(ref vc) = nc.vector_count {
            push_abi_instr_seeds(
                context,
                seeds,
                &vc.instruction,
                "regalloc::abi_call_vcount",
                "regalloc::abi_call_vcount_phys_arg",
                "regalloc::abi_call_vcount_int_arg",
                Some((vc.count_operand, 0)),
            );
        }
        push_abi_instr_seeds(
            context,
            seeds,
            &nc.align_stack,
            "regalloc::abi_call_align",
            "regalloc::abi_call_align_phys_arg",
            "regalloc::abi_call_align_int_arg",
            None,
        );
        push_abi_instr_seeds(
            context,
            seeds,
            &nc.restore_stack,
            "regalloc::abi_call_restore",
            "regalloc::abi_call_restore_phys_arg",
            "regalloc::abi_call_restore_int_arg",
            None,
        );
    }

    if let Some(ret_kind) = target.native_return() {
        seeds.push(SeedRow::rel(
            "regalloc::abi_ret",
            vec![SeedVal::Kind(ret_kind)],
        ));
        if let Some(schema) = crate::registry::schema_for_kind(ret_kind) {
            for (slot, p) in schema.desc.operands.iter().enumerate() {
                let s = slot as u32;
                if p.name == "rd" || p.name == "dst" {
                    if let Some(&(z_cls, z_idx)) = zero_regs.first()
                        && let Some(&cid) = classes.iter().find(|c| c.name() == z_cls)
                    {
                        seeds.push(SeedRow::rel(
                            "regalloc::abi_ret_phys_arg",
                            vec![
                                SeedVal::Nat(s),
                                SeedVal::Str(cid.dialect()),
                                SeedVal::Str(cid.name()),
                                SeedVal::Nat(u32::from(z_idx)),
                            ],
                        ));
                    } else {
                        seeds.push(SeedRow::rel(
                            "regalloc::abi_ret_phys_arg",
                            vec![
                                SeedVal::Nat(s),
                                SeedVal::Str(abi.sp.0.dialect()),
                                SeedVal::Str(abi.sp.0.name()),
                                SeedVal::Nat(u32::from(abi.sp.1)),
                            ],
                        ));
                    }
                } else if matches!(p.name, "rs1" | "rn" | "src") {
                    if let Some(ra) = abi.ra {
                        seeds.push(SeedRow::rel(
                            "regalloc::abi_ret_phys_arg",
                            vec![
                                SeedVal::Nat(s),
                                SeedVal::Str(ra.0.dialect()),
                                SeedVal::Str(ra.0.name()),
                                SeedVal::Nat(u32::from(ra.1)),
                            ],
                        ));
                    }
                } else {
                    seeds.push(SeedRow::rel(
                        "regalloc::abi_ret_int_arg",
                        vec![SeedVal::Nat(s), SeedVal::Int(0)],
                    ));
                }
            }
        }
    }

    if let Some(nb) = target.native_branches() {
        let tslot = schema_slot(nb.jump.kind, nb.jump.symbol_operand);
        seeds.push(SeedRow::rel(
            "regalloc::abi_jump",
            vec![SeedVal::Kind(nb.jump.kind), SeedVal::Nat(tslot)],
        ));
    }

    seeds.push(SeedRow::rel(
        "regalloc::abi_stack_align",
        vec![SeedVal::Int(i64::from(abi.stack.align))],
    ));
    seeds.push(SeedRow::rel(
        "regalloc::abi_slot_size",
        vec![SeedVal::Int(i64::from(abi.stack.slot_size))],
    ));
    seeds.push(SeedRow::rel(
        "regalloc::abi_sp",
        vec![
            SeedVal::Str(abi.sp.0.dialect()),
            SeedVal::Str(abi.sp.0.name()),
            SeedVal::Nat(u32::from(abi.sp.1)),
        ],
    ));
    for (ord, &cs) in abi.callee_saved.iter().enumerate() {
        let cs_span = cs.0.span(cs.1);
        if let Some(pos) = span_list.iter().position(|&x| x == cs_span) {
            seeds.push(SeedRow::rel(
                "regalloc::abi_callee_saved",
                vec![
                    SeedVal::Nat(ord as u32),
                    SeedVal::Nat((pos + 1) as u32),
                    SeedVal::Str(cs.0.dialect()),
                    SeedVal::Str(cs.0.name()),
                    SeedVal::Nat(u32::from(cs.1)),
                ],
            ));
        }
    }
    if let Some(sa) = target.stack_address() {
        let s_base = schema_slot(sa.store, sa.base);
        let s_disp = schema_slot(sa.store, sa.displacement);
        let s_src = crate::registry::schema_for_kind(sa.store)
            .and_then(|s| {
                s.desc
                    .operands
                    .iter()
                    .position(|p| p.name != sa.base && p.name != sa.displacement)
            })
            .unwrap_or(2) as u32;
        seeds.push(SeedRow::rel(
            "regalloc::abi_stack_store",
            vec![
                SeedVal::Kind(sa.store),
                SeedVal::Nat(s_base),
                SeedVal::Nat(s_disp),
                SeedVal::Nat(s_src),
            ],
        ));
        let l_dst = schema_slot(sa.load, sa.destination);
        let l_base = schema_slot(sa.load, sa.base);
        let l_disp = schema_slot(sa.load, sa.displacement);
        seeds.push(SeedRow::rel(
            "regalloc::abi_stack_load",
            vec![
                SeedVal::Kind(sa.load),
                SeedVal::Nat(l_dst),
                SeedVal::Nat(l_base),
                SeedVal::Nat(l_disp),
            ],
        ));
    }
    if let Some(pcs) = target.parallel_copy_stack() {
        let mut seen_files: Vec<&'static str> = Vec::new();
        for acc in &pcs.accesses {
            if seen_files.contains(&acc.class.file()) {
                continue;
            }
            seen_files.push(acc.class.file());
            let s_base = schema_slot(acc.save, acc.base);
            let s_disp = schema_slot(acc.save, acc.displacement);
            let s_src = schema_slot(acc.save, acc.source);
            seeds.push(SeedRow::rel(
                "regalloc::abi_file_store",
                vec![
                    SeedVal::Str(acc.class.file()),
                    SeedVal::Str(acc.class.dialect()),
                    SeedVal::Str(acc.class.name()),
                    SeedVal::Kind(acc.save),
                    SeedVal::Nat(s_base),
                    SeedVal::Nat(s_disp),
                    SeedVal::Nat(s_src),
                ],
            ));
            let l_dst = schema_slot(acc.restore, acc.destination);
            let l_base = schema_slot(acc.restore, acc.base);
            let l_disp = schema_slot(acc.restore, acc.displacement);
            seeds.push(SeedRow::rel(
                "regalloc::abi_file_load",
                vec![
                    SeedVal::Str(acc.class.file()),
                    SeedVal::Str(acc.class.dialect()),
                    SeedVal::Str(acc.class.name()),
                    SeedVal::Kind(acc.restore),
                    SeedVal::Nat(l_dst),
                    SeedVal::Nat(l_base),
                    SeedVal::Nat(l_disp),
                ],
            ));
        }
    }
}

impl RegisterAllocationPass {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn for_target(target: &dyn TargetMachine, context: &Context) -> Self {
        Self::build_for_target(target, context, false)
    }

    pub fn for_target_physical(target: &dyn TargetMachine, context: &Context) -> Self {
        Self::build_for_target(target, context, true)
    }

    fn build_for_target(
        target: &dyn TargetMachine,
        context: &Context,
        physical_mode: bool,
    ) -> Self {
        let info = target.register_info();
        let abi = target.abi();
        let mut reserved = abi.reserved.to_vec();
        if !reserved.contains(&abi.sp) {
            reserved.push(abi.sp);
        }
        let mut class_ids = Vec::with_capacity(info.classes.len());
        for c in info.classes {
            let class = RegClassId::new(c);
            let _ = RegClassType::new(context, class);
            class_ids.push(class);
        }
        let scalar_classes = target
            .target_helpers()
            .map_or(&[][..], |h| h.scalar_classes);
        let prep_seeds = build_regalloc_prep_seeds(&class_ids, scalar_classes);
        let seeds = build_regalloc_seeds(
            &class_ids,
            &reserved,
            abi.callee_saved,
            scalar_classes,
            physical_mode,
            Some((target, context)),
        );
        Self {
            configured: true,
            classes: class_ids,
            reserved,
            callee_saved: abi.callee_saved.to_vec(),
            hardwired_zero: target.hardwired_zero_registers().to_vec(),
            prep_seeds,
            seeds,
        }
    }

    pub fn from_parts(
        context: &Context,
        classes: &'static [RegClassInfo],
        reserved: &[PhysReg],
        callee_saved: &[PhysReg],
        hardwired_zero: &[(&'static str, u16)],
        _dialect: Option<&str>,
        _instructions: &[&'static InstrInfo],
    ) -> Self {
        let mut class_ids = Vec::with_capacity(classes.len());
        for info in classes {
            let class = RegClassId::new(info);
            let _ = RegClassType::new(context, class);
            class_ids.push(class);
        }
        let prep_seeds = build_regalloc_prep_seeds(&class_ids, &[]);
        let seeds = build_regalloc_seeds(&class_ids, reserved, callee_saved, &[], false, None);
        Self {
            configured: true,
            classes: class_ids,
            reserved: reserved.to_vec(),
            callee_saved: callee_saved.to_vec(),
            hardwired_zero: hardwired_zero.to_vec(),
            prep_seeds,
            seeds,
        }
    }

    pub fn classes(&self) -> &[RegClassId] {
        &self.classes
    }

    pub fn reserved(&self) -> &[PhysReg] {
        &self.reserved
    }

    pub fn callee_saved(&self) -> &[PhysReg] {
        &self.callee_saved
    }

    pub fn hardwired_zero(&self) -> &[(&'static str, u16)] {
        &self.hardwired_zero
    }
}

crate::register_pass!(RegisterAllocationPass, "register-allocation");

impl Pass for RegisterAllocationPass {
    fn name(&self) -> &'static str {
        "register-allocation"
    }

    fn schedule(&self, _root: OpId) -> Result<CompiledPass, PassError> {
        if !self.configured {
            return Err(PassError::InvalidRuleSet(
                "register-allocation requires target register metadata".into(),
            ));
        }
        let prep = CompiledPass::from_bitcode(prep_generated::BITCODE, Vec::new())?
            .with_extern_kinds(prep_generated::extern_slots())
            .with_seeds(self.prep_seeds.clone())
            .single_round();
        Ok(CompiledPass::from_bitcode(generated::BITCODE, Vec::new())?
            .with_extern_kinds(generated::extern_slots())
            .with_seeds(self.seeds.clone())
            .with_pre_stage(prep))
    }
}
