use tir::expr::ExprView;
use tir::helpers::dialect;

pub mod abi;
mod abi_stack_pass;
pub mod asm_desc;
pub mod asm_syntax;
pub mod binary;
mod block_layout;
pub mod dependence;
pub mod exec;
pub mod isel;
mod lexer;
pub mod operand;
mod operations;
mod parser;
pub mod pipeline;
pub mod prealloc;
mod printer;
pub mod regalloc;
mod registers;
pub mod sched;
mod sched_pass;
pub mod shuffle_order;
pub mod target;
mod target_boilerplate;
mod verify;

pub use operations::*;
pub use target::{
    ModelCheckTarget, TARGETS, TargetInfo, TargetMachine, select_target, select_target_with_abi,
    supported_targets,
};
pub use target_boilerplate::{apply_mattr, normalize_name};

pub(crate) use registers::execution_phys_regs_into;
pub use registers::{
    ASSIGNMENT_KEY, CLOBBERS_KEY, ImplicitReg, OpRegs, PHYS_REG_TERM, PINS_KEY, PhysReg,
    REG_ASSIGN_TERM, RegAssignment, RegClassType, RegRole, SLOT_PIN_TERM, SPILL_SLOT_TERM,
    SPILL_SLOTS_KEY, USES_KEY, decode_phys_expr, decode_phys_view, execution_regs, op_regs,
    phys_expr, reg_class_type_parser, register_operand, slot_pin, spill_slots_of, type_class,
    value_class,
};

pub use abi_stack_pass::{AbiLowerPass, StackLowerPass};
pub use block_layout::MachineBlockLayoutPass;
pub use dependence::{Dependences, verify_block_order};
pub use sched_pass::{InstructionSchedulePass, SchedMode};
pub use shuffle_order::ShuffleMachineOrderPass;
pub use verify::verify_machine_ir;

pub use lexer::Token;
pub use lexer::lex;
pub use parser::{AsmInstructionParser, AsmParser};
pub use printer::{AsmPrintError, AsmPrinter};
use tir::sem::{AtomicRmwOp, MemOrdering};
use tir::utils::APInt;

/// Decodes a 32-bit little-endian machine word into a freshly-built op in the
/// given `Context`, returning its id, or `None` if no instruction matches. The
/// inverse of an instruction's [`binary::EncodeSpec`], generated per backend
/// from the same TMDL encoding tables and used to execute raw machine code
/// (e.g. an ELF).
pub type InstructionDecoder = fn(&tir::Context, u32) -> Option<tir::OpId>;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SimTrap {
    MissingRegister {
        class: String,
        index: u16,
    },
    MissingAttribute {
        op: &'static str,
        attribute: &'static str,
    },
    InvalidAttribute {
        op: &'static str,
        attribute: &'static str,
    },
    InvalidInstruction {
        op: &'static str,
        reason: String,
    },
    BadAddress {
        address: u64,
        size: usize,
    },
    /// A mapped-memory access failed before observing or changing bytes.
    MemoryFault {
        address: u64,
        size: usize,
        access: &'static str,
        reason: &'static str,
    },
    ProgramNotLoaded,
    PcNotMapped {
        pc: u64,
    },
    MaxCyclesExceeded {
        max_cycles: u64,
        until_pc: u64,
    },
    /// A synchronous exception raised by instruction semantics (TMDL `trap`,
    /// e.g. ecall/ebreak) that no installed handler absorbed. `cause` uses the
    /// target's cause encoding (RISC-V mcause for the riscv backend).
    Exception {
        cause: u64,
        pc: u64,
    },
}

/// A value written back to a register by instruction semantics: a scalar
/// (`APInt`, ≤64 bits) or a vector (`RawBits`, byte lanes) result.
pub enum RegisterValue {
    Int(APInt),
    Bits(tir::utils::RawBits),
}

impl RegisterValue {
    /// The low 64 bits (for a PC write, which is always scalar).
    pub fn to_u64(&self) -> u64 {
        match self {
            RegisterValue::Int(v) => v.to_u64(),
            RegisterValue::Bits(b) => b.resized(64).to_apint().to_u64(),
        }
    }
}

pub trait MachineContext {
    fn read_register(&self, class: &str, index: u16) -> Result<APInt, SimTrap>;
    fn write_register(&mut self, class: &str, index: u16, value: APInt) -> Result<(), SimTrap>;
    /// Read a register wider than a word (e.g. a 128-bit SIMD register) as raw
    /// byte lanes. The default handles ≤64-bit classes by widening the scalar
    /// value; register files with >64-bit classes override this.
    fn read_register_bits(&self, class: &str, index: u16) -> Result<tir::utils::RawBits, SimTrap> {
        Ok(tir::utils::RawBits::from_apint(
            &self.read_register(class, index)?,
        ))
    }
    /// Write a register from raw byte lanes (a vector result). The default narrows
    /// to a scalar for ≤64-bit classes; wide register files override this.
    fn write_register_bits(
        &mut self,
        class: &str,
        index: u16,
        value: tir::utils::RawBits,
    ) -> Result<(), SimTrap> {
        self.write_register(class, index, value.to_apint())
    }
    /// Write either a scalar or vector interpreter result, dispatching to the
    /// matching typed method.
    fn write_register_value(
        &mut self,
        class: &str,
        index: u16,
        value: RegisterValue,
    ) -> Result<(), SimTrap> {
        match value {
            RegisterValue::Int(v) => self.write_register(class, index, v),
            RegisterValue::Bits(b) => self.write_register_bits(class, index, b),
        }
    }
    fn read_memory(&self, address: u64, size: usize) -> Result<u64, SimTrap>;
    fn write_memory(&mut self, address: u64, size: usize, value: u64) -> Result<(), SimTrap>;
    /// Write a complete byte range, with no bytes changed on failure.
    /// Contexts must override this to support writes wider than one word.
    fn write_memory_bytes(&mut self, address: u64, bytes: &[u8]) -> Result<(), SimTrap> {
        if bytes.is_empty() {
            return Ok(());
        }
        if bytes.len() > 8 {
            return Err(SimTrap::InvalidInstruction {
                op: "<machine-context>",
                reason: "whole-range wide memory writes are not supported".into(),
            });
        }
        let mut word = [0; 8];
        word[..bytes.len()].copy_from_slice(bytes);
        self.write_memory(address, bytes.len(), u64::from_le_bytes(word))
    }

    /// Read `size` bytes and register a reservation covering the access. The
    /// default has no reservation concept and behaves like a plain read.
    fn load_reserved(
        &mut self,
        address: u64,
        size: usize,
        _ord: MemOrdering,
    ) -> Result<u64, SimTrap> {
        self.read_memory(address, size)
    }
    /// Write `value` iff a valid reservation covers the access, returning success.
    /// The default has no reservation concept, so the write always succeeds.
    fn store_conditional(
        &mut self,
        address: u64,
        size: usize,
        value: u64,
        _ord: MemOrdering,
    ) -> Result<bool, SimTrap> {
        self.write_memory(address, size, value)?;
        Ok(true)
    }
    /// Single-copy-atomic read-modify-write; returns the old memory value. The
    /// default reads, applies `op` at `size*8` bits, and writes back.
    fn atomic_rmw(
        &mut self,
        op: AtomicRmwOp,
        address: u64,
        size: usize,
        value: u64,
        _ord: MemOrdering,
    ) -> Result<u64, SimTrap> {
        let old = self.read_memory(address, size)?;
        let width = (size as u64) * 8;
        let result = op.apply(APInt::new(width, old), APInt::new(width, value));
        self.write_memory(address, size, result.to_u64())?;
        Ok(old)
    }
    /// Memory/instruction fence. The default has no ordering state and is a no-op.
    fn fence(&mut self, _pred: u32, _succ: u32, _kind: u32) -> Result<(), SimTrap> {
        Ok(())
    }
    fn read_pc(&self) -> u64;
    fn write_pc(&mut self, value: u64);
    /// The value of a TMDL ISA parameter (e.g. RISC-V `XLEN`) under the selected
    /// target configuration, or `None` when unconfigured (behaviors then fall
    /// back to the widest TMDL value).
    fn isa_param(&self, name: &str) -> Option<i64> {
        let _ = name;
        None
    }
    /// Raise a synchronous exception from instruction semantics (TMDL `trap`).
    /// Implementations may absorb it (e.g. emulate an environment call) and
    /// return `Ok`; the default surfaces it as a [`SimTrap::Exception`].
    fn raise_exception(&mut self, cause: u64) -> Result<(), SimTrap> {
        Err(SimTrap::Exception {
            cause,
            pc: self.read_pc(),
        })
    }
}

/// Adapts a [`MachineContext`] to [`tir::sem::Memory`] for instruction behavior
/// evaluation. A single shared type: the target is already a `dyn`, so a
/// per-instruction adapter would only duplicate the whole interpreter through
/// monomorphization.
pub struct MachineMemory<'a>(pub &'a mut dyn MachineContext);

impl tir::sem::Memory for MachineMemory<'_> {
    type Error = SimTrap;

    fn read_memory(&mut self, address: u64, size: usize) -> Result<u64, Self::Error> {
        self.0.read_memory(address, size)
    }

    fn write_memory(&mut self, address: u64, size: usize, value: u64) -> Result<(), Self::Error> {
        self.0.write_memory(address, size, value)
    }

    fn write_memory_bytes(
        &mut self,
        address: u64,
        size: usize,
        value: tir::utils::RawBits,
    ) -> Result<(), Self::Error> {
        let mut bytes = value.bytes().to_vec();
        bytes.resize(size, 0);
        self.0.write_memory_bytes(address, &bytes)
    }

    fn load_reserved(
        &mut self,
        address: u64,
        size: usize,
        ord: MemOrdering,
    ) -> Result<u64, Self::Error> {
        self.0.load_reserved(address, size, ord)
    }

    fn store_conditional(
        &mut self,
        address: u64,
        size: usize,
        value: u64,
        ord: MemOrdering,
    ) -> Result<bool, Self::Error> {
        self.0.store_conditional(address, size, value, ord)
    }

    fn atomic_rmw(
        &mut self,
        op: AtomicRmwOp,
        address: u64,
        size: usize,
        value: u64,
        ord: MemOrdering,
    ) -> Result<u64, Self::Error> {
        self.0.atomic_rmw(op, address, size, value, ord)
    }

    fn fence(&mut self, pred: u32, succ: u32, kind: u32) -> Result<(), Self::Error> {
        self.0.fence(pred, succ, kind)
    }
}

/// A hardware performance counter a target maps onto one of its registers
/// (e.g. the RISC-V `cycle`/`time`/`instret` CSRs). The `High` variants
/// deliver the upper 32 bits of the 64-bit counter, for targets that split
/// counters across two registers (RV32 `cycleh`/`timeh`/`instreth`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PerfCounter {
    Cycles,
    Time,
    InstructionsRetired,
    CyclesHigh,
    TimeHigh,
    InstructionsRetiredHigh,
}

/// How an instruction affects control flow, derived at TMDL-compile time from
/// whether (and on which paths) its `behavior` assigns the `PC` register.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ControlFlow {
    /// Never writes PC: a sequential instruction.
    None,
    /// Writes PC only on some paths: a conditional branch, subject to
    /// direction prediction.
    Conditional,
    /// Writes PC on every path: a jump/call/return.
    Unconditional,
}

/// What executing an instruction does to data memory, derived from the memory
/// builtins its TMDL behavior invokes.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct MemoryEffects {
    pub reads: bool,
    pub writes: bool,
}

impl MemoryEffects {
    pub const NONE: MemoryEffects = MemoryEffects {
        reads: false,
        writes: false,
    };
}

#[derive(Debug, Clone, Copy)]
pub struct CopyPorts {
    pub src: &'static str,
    pub dst: &'static str,
}

/// Everything the backend knows about one opcode, as one `'static` record.
///
/// Every per-opcode fact is a field here, reached through
/// [`MachineInstruction::info`] by type — printing, encoding, patching,
/// execution, register semantics, cost and scheduling. There is no string-keyed
/// side table to fall out of sync with; the op name is the one key, and machines
/// are indices into [`InstrInfo::sched`].
pub struct InstrInfo {
    /// The op's registered name, and the one key identifying this opcode.
    pub name: &'static str,
    pub mnemonic: &'static str,
    /// Encoded size in bytes over the encoding's shapes: `(min, max)`. Equal
    /// for a fixed-width instruction; the widest shape is what a fixup takes.
    pub width_bytes: (u8, u8),
    pub control_flow: ControlFlow,
    pub program: exec::Program,
    /// Physical register operands in the assembly form and their access roles.
    pub register_operands: &'static [(&'static str, RegRole)],
    /// Fixed registers the behavior touches without naming them in an operand.
    pub implicit_regs: &'static [ImplicitReg],
    /// FP flag accumulations that an out-of-order scheduler may rename independently.
    pub implicit_or_updates: &'static [PhysReg],
    /// A plain register-to-register copy recognized from the TMDL behavior.
    pub copy: Option<CopyPorts>,
    pub effects: MemoryEffects,
    /// Assembly syntax, or `None` for an opcode with no textual form.
    pub asm: Option<&'static asm_desc::InstrDesc>,
    pub encode: Option<&'static binary::EncodeSpec>,
    /// Machine-independent cost (a latency proxy) from the TMDL `unit` defaults.
    pub cost: u32,
    /// Scheduling class per machine, indexed by [`sched::MachineModel::id`].
    /// Empty for an opcode no machine describes.
    pub sched: &'static [sched::InstrSchedClass],
    /// Ordered conditional scheduling cases per machine, indexed like `sched`.
    pub latency_cases: &'static [&'static [sched::LatencyCase]],
}

impl InstrInfo {
    /// The neutral record the generated ones are written against: nothing
    /// modeled. A generated `InstrInfo` spells only the facts that depart from
    /// it, so an opcode with no syntax, encoding or schedule stays one line per
    /// fact it actually has.
    pub const BASE: InstrInfo = InstrInfo {
        name: "",
        mnemonic: "",
        width_bytes: (0, 0),
        control_flow: ControlFlow::None,
        program: exec::Program::Unsupported("instruction has no behavior"),
        register_operands: &[],
        implicit_regs: &[],
        implicit_or_updates: &[],
        copy: None,
        effects: MemoryEffects::NONE,
        asm: None,
        encode: None,
        cost: 1,
        sched: &[],
        latency_cases: &[],
    };

    /// Resolve the instruction's scheduling class from its entry state. The first
    /// matching case wins; a false condition continues to the next case. An
    /// unavailable or unevaluable condition stops selection and uses the static
    /// fallback. A matching case without micro-ops inherits the fallback routes.
    pub fn sched_for(
        &self,
        instance: &tir::OpHandle,
        machine: &sched::MachineModel,
        context: &mut dyn MachineContext,
    ) -> sched::InstrSchedClass {
        let mut class = self.sched_on(machine);
        for case in self
            .latency_cases
            .get(machine.id)
            .copied()
            .unwrap_or_default()
        {
            match case.matches(instance, context, self.name) {
                Some(true) => {
                    class.latency = case.latency;
                    if let Some(uops) = case.uops {
                        class.uops = uops;
                    }
                    break;
                }
                Some(false) => {}
                None => break,
            }
        }
        class
    }

    /// This opcode's scheduling class on `machine`, or
    /// [`sched::InstrSchedClass::DEFAULT`] when no machine describes it or
    /// `machine` is not one of the target's (see [`sched::MachineModel::id`]).
    pub fn sched_on(&self, machine: &sched::MachineModel) -> sched::InstrSchedClass {
        self.sched
            .get(machine.id)
            .copied()
            .unwrap_or(sched::InstrSchedClass::DEFAULT)
    }

    /// How many bytes this instruction encodes to for `instance`, falling back
    /// to the widest declared encoding when no shape matches.
    pub fn width_bytes_for(&self, instance: &tir::OpHandle) -> u8 {
        match self.encode {
            Some(spec) => binary::encoded_width(instance, spec, &RegAssignment::default()),
            None => self.width_bytes.1,
        }
    }
}

/// Build the memory resource effect entry for a machine op that touches memory.
pub fn memory_resource_effects(
    op: &tir::OpHandle,
    writes_memory: bool,
) -> Vec<tir::ResourceEffect> {
    let resource = tir::builtin::StateResource::Memory;
    let access = if writes_memory {
        tir::ResourceAccess::Change
    } else {
        tir::ResourceAccess::Read
    };
    let view = op.context.view();
    let matches_resource = |value: &tir::ValueId| {
        tir::builtin::StateType::view(view.get_value(*value).ty()).map(|state| state.resource())
            == Some(resource)
    };
    vec![tir::ResourceEffect {
        resource,
        access,
        observed: op
            .state_operands()
            .into_iter()
            .filter(matches_resource)
            .collect(),
        produced: op
            .state_results()
            .into_iter()
            .filter(matches_resource)
            .collect(),
    }]
}

pub trait MachineInstruction {
    fn info(&self) -> &'static InstrInfo;
    fn instance(&self) -> &tir::OpHandle;
    fn verify_immediates(&self, _context: &tir::Context) -> Result<(), tir::Error> {
        Ok(())
    }
    /// Scheduling facts for this instance, using register values before execution.
    /// See [`InstrInfo::sched_for`] for first-match and fallback behavior.
    fn sched_on(
        &self,
        machine: &sched::MachineModel,
        context: &mut dyn MachineContext,
    ) -> sched::InstrSchedClass {
        self.info().sched_for(self.instance(), machine, context)
    }
    fn mnemonic(&self) -> &'static str {
        self.info().mnemonic
    }
    /// How many bytes this instruction encodes to: the width of the shape its
    /// operands select, so a guarded encoding reports what it actually emits.
    /// Operands still holding values (before register allocation) select no
    /// shape, and the widest is reported.
    fn width_bytes(&self) -> u8 {
        self.info().width_bytes_for(self.instance())
    }
    fn execute(&self, machine: &mut dyn MachineContext) -> Result<(), SimTrap> {
        exec::run(self.instance(), self.info(), machine)
    }
    fn control_flow(&self) -> ControlFlow {
        self.info().control_flow
    }
}

/// Print a machine operation in generic attribute-free syntax.
pub fn print_machine_op<T: tir::Operation + MachineInstruction>(
    fmt: &mut tir::IRFormatter,
    op: &T,
) -> Result<(), std::fmt::Error> {
    tir::operation::print_generic_op(op.handle(), fmt)?;
    fmt.write("\n")
}

/// Parse a machine operation in generic attribute-free syntax.
pub fn parse_machine_op<T: tir::Operation>(
    parser: &mut tir::parse::text::Parser,
    context: &tir::Context,
    _info: &InstrInfo,
) -> Result<Box<dyn tir::Operation>, (tir::parse::Span, tir::Error)> {
    tir::parse::ir::parse_generic_op::<T>(parser, context)
}

/// Whether the operation exists only to name a memory state: the root of a
/// chain, a merge of several, or the re-naming of a merge. They carry the
/// mid-end's memory order into machine IR and assemble to nothing.
pub fn names_memory_state(op: &tir::OpHandle) -> bool {
    let kind = op.kind();
    kind == <tir::state::EntryStateOp as tir::Operation>::native_identity()
        || kind == <tir::state::JoinOp as tir::Operation>::native_identity()
        || kind == <tir::state::SplitOp as tir::Operation>::native_identity()
}

/// Print a virtual branch/terminator op for debugging.
pub fn print_branch<T: tir::Operation>(
    fmt: &mut tir::IRFormatter,
    op: &T,
) -> Result<(), std::fmt::Error> {
    tir::operation::print_generic_op(op.handle(), fmt)?;
    fmt.write("\n")
}

/// The successor blocks a branch-shaped op transfers control to: every block
/// referenced by one of its typed operands (directly or inside `cfg.target`).
pub fn branch_successors(op: &dyn tir::Operation) -> Vec<tir::BlockId> {
    let edges = op.handle().context.view().op_successors(op.id());
    if !edges.is_empty() {
        return edges.into_iter().map(|(block, _)| block).collect();
    }
    let ctx = &op.handle().context;
    let ir = ctx.view();
    let mut blocks = Vec::new();
    for expr in op.expr_operands() {
        collect_expr_blocks(&ir, expr, &mut blocks);
    }
    blocks
}

fn collect_expr_blocks(ir: &tir::IrView<'_>, expr: tir::ExprId, out: &mut Vec<tir::BlockId>) {
    match ir.expr(expr) {
        ExprView::Block(b) => out.push(b),
        ExprView::Option(Some(inner)) => collect_expr_blocks(ir, inner, out),
        ExprView::List(items) => {
            for &item in items.iter() {
                collect_expr_blocks(ir, item, out);
            }
        }
        ExprView::Term { args, .. } => {
            for &arg in args.iter() {
                collect_expr_blocks(ir, arg, out);
            }
        }
        _ => {}
    }
}

pub(crate) fn fallthrough_branch(
    context: &tir::Context,
    block: tir::BlockId,
    next: tir::BlockId,
) -> Option<tir::OpId> {
    let op_ids = context.get_block(block).op_ids();
    fallthrough_branch_in(context, &op_ids, next)
}

pub(crate) fn fallthrough_branch_in(
    context: &tir::Context,
    op_ids: &[tir::OpId],
    next: tir::BlockId,
) -> Option<tir::OpId> {
    for &op_id in op_ids.iter().rev() {
        let op = context.get_op(op_id);
        match asm_item(&op) {
            AsmItem::Skip => continue,
            AsmItem::Instruction => {
                let instruction = op.clone().as_interface::<dyn MachineInstruction>()?;
                let info = instruction.info();
                if info.control_flow != ControlFlow::Unconditional
                    || info.effects != MemoryEffects::NONE
                {
                    return None;
                }
                let registers = execution_regs(&op);
                return (registers.defs.is_empty()
                    && registers.phys_defs.is_empty()
                    && branch_successors(op.as_dyn_op().as_ref()) == [next])
                .then_some(op_id);
            }
            _ => return None,
        }
    }
    None
}

/// Extract an integer from a typed expression view.
pub fn as_int_expr(expr: Option<ExprView>) -> Option<i64> {
    match expr? {
        ExprView::Int(v) => Some(v),
        ExprView::Bits(b) => Some(b.to_u64() as i64),
        _ => None,
    }
}

/// Extract a string from a typed expression view.
pub fn as_string_expr(context: &tir::Context, expr: Option<ExprView>) -> Option<String> {
    match expr? {
        ExprView::String(sym) => Some(context.resolve(sym)),
        _ => None,
    }
}

/// What one operation of an assembly module contributes to the output. The
/// assembly printer and the object writer emit the same items, in their own
/// notations, and classify them here.
pub enum AsmItem {
    /// Notation, not code: a terminator, a memory-state name, a type
    /// definition, or a declaration resolved at link time.
    Skip,
    Section(SectionOp),
    Symbol,
    Literal,
    DataReloc,
    Instruction,
}

pub fn asm_item(op: &tir::OpHandle) -> AsmItem {
    let kind = op.kind();
    if kind == <crate::builtin::ModuleEndOp as tir::Operation>::native_identity()
        || kind == <SectionEndOp as tir::Operation>::native_identity()
        || kind == <SymbolEndOp as tir::Operation>::native_identity()
        || kind == <BlockEndOp as tir::Operation>::native_identity()
        || kind == <tir::state::EntryStateOp as tir::Operation>::native_identity()
        || kind == <tir::state::JoinOp as tir::Operation>::native_identity()
        || kind == <tir::state::SplitOp as tir::Operation>::native_identity()
        || kind == <crate::func::DeclareOp as tir::Operation>::native_identity()
        || kind == <crate::builtin::TypeDefOp as tir::Operation>::native_identity()
    {
        return AsmItem::Skip;
    }
    if kind == <crate::builtin::GlobalOp as tir::Operation>::native_identity() {
        if op
            .clone()
            .as_op::<crate::builtin::GlobalOp>()
            .is_some_and(|global| global.is_external())
        {
            return AsmItem::Skip;
        }
        return AsmItem::Instruction;
    }
    if kind == <SectionOp as tir::Operation>::native_identity()
        && let Some(section) = op.clone().as_op::<SectionOp>()
    {
        return AsmItem::Section(section);
    }
    if kind == <SymbolOp as tir::Operation>::native_identity()
        || kind == <crate::func::FuncOp as tir::Operation>::native_identity()
    {
        return AsmItem::Symbol;
    }
    if kind == <LiteralOp as tir::Operation>::native_identity() {
        return AsmItem::Literal;
    }
    if kind == <DataRelocOp as tir::Operation>::native_identity() {
        return AsmItem::DataReloc;
    }
    AsmItem::Instruction
}

/// The blocks of an `asm.symbol` op's body region, in program order.
pub fn symbol_body_blocks(context: &tir::Context, op: &tir::OpHandle) -> Vec<tir::BlockId> {
    let Some(&region_id) = op.regions().first() else {
        return Vec::new();
    };
    context.get_region(region_id).block_ids()
}

dialect! {
    AsmDialect {
        name: "asm",
        operations: [
            SectionOp,
            SectionEndOp,
            SymbolOp,
            SymbolEndOp,
            LiteralOp,
            DataRelocOp,
            SymbolAddressOp,
            BlockEndOp,
            VirtualReturnOp,
            VirtualBranchOp,
            ParallelCopyOp,
            VirtualCallOp,
            VirtualIndirectCallOp,
        ],
    }
}
