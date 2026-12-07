use linkme::distributed_slice;
use tir::{CompiledPass, Context, OpId, Pass, PassError};

use crate::backend::{InstrInfo, PhysReg, RegClassType, TargetMachine};

/// Link-time registry of every target's static register class table.
#[distributed_slice]
pub static REG_CLASS_TABLES: [&'static [RegClassInfo]];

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
}

impl RegisterAllocationPass {
    pub fn new() -> Self {
        Self::default()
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
        _dialect: Option<&str>,
        _instructions: &[&'static InstrInfo],
    ) -> Self {
        let mut class_ids = Vec::with_capacity(classes.len());
        for info in classes {
            let class = RegClassId::new(info);
            let _ = RegClassType::new(context, class);
            class_ids.push(class);
        }
        Self {
            configured: true,
            classes: class_ids,
            reserved: reserved.to_vec(),
            callee_saved: callee_saved.to_vec(),
            hardwired_zero: hardwired_zero.to_vec(),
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
        let mut compiled = CompiledPass::from_bitcode(generated::BITCODE, Vec::new())?;
        compiled = compiled.with_backend(std::sync::Arc::new(
            crate::backend_commit::BackendPassConfig {
                classes: self.classes.clone(),
                reserved: self.reserved.clone(),
                callee_saved: self.callee_saved.clone(),
                hardwired_zero: self.hardwired_zero.clone(),
                ..Default::default()
            },
        ));
        Ok(compiled)
    }
}
