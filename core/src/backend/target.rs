//! Target abstraction shared by the codegen and simulation tools.
//!
//! A [`TargetMachine`] bundles everything a backend exposes behind a single
//! object: dialect registration, an instruction-selection pass,
//! an assembly parser and the cycle-approximate machine
//! models. Each backend crate implements this trait and registers itself with
//! the [`TARGETS`] registry via `register_target!`; tools depend on the backend
//! crates directly to link their registrations and resolve targets through
//! [`select_target`].

use linkme::distributed_slice;
use tir::{Context, ExprId, NativeIdentity};

use crate::backend::AsmParser;
use crate::backend::binary::ObjectFormatInfo;
use crate::backend::isel::InstructionSelectPass;
use crate::backend::regalloc::RegisterInfo;
use crate::backend::sched::MachineModel;

/// TMDL inputs and selected ISA features needed to build a retirement checker.
pub struct ModelCheckTarget {
    /// Root TMDL ISA used to resolve architectural parameters.
    pub isa: &'static str,
    /// TMDL ISA and extension names enabled for this target selection.
    pub features: Vec<&'static str>,
    /// Definition sources embedded into the target backend at build time.
    pub sources: &'static [(&'static str, &'static str)],
}

/// A native instruction with an immediate that carries a symbol relocation.
#[derive(Clone)]
pub struct SymbolInstruction {
    pub kind: NativeIdentity,
    pub symbol_operand: &'static str,
}

/// A physical instruction whose operands are fixed by the ABI.
#[derive(Clone)]
pub struct AbiInstruction {
    pub kind: NativeIdentity,
    pub operands: Vec<(&'static str, ExprId)>,
}

/// A native register-to-register move for one register view.
#[derive(Clone)]
pub struct RegisterCopy {
    pub kind: NativeIdentity,
    pub source: &'static str,
    pub destination: &'static str,
}

/// A native indirect call and the ABI register used to hold its target.
#[derive(Clone)]
pub struct IndirectCallInstruction {
    pub kind: NativeIdentity,
    pub target_operand: &'static str,
    pub register: crate::backend::PhysReg,
}

/// The instruction that supplies the count of vector-register ABI arguments.
#[derive(Clone)]
pub struct VectorCountInstruction {
    pub instruction: AbiInstruction,
    pub count_operand: &'static str,
}

/// Target instructions for calls with register arguments.
#[derive(Clone)]
pub struct NativeCall {
    pub call: SymbolInstruction,
    pub indirect: IndirectCallInstruction,
    pub address: SymbolInstruction,
    pub align_stack: AbiInstruction,
    pub restore_stack: AbiInstruction,
    pub vector_count: Option<VectorCountInstruction>,
    pub memset: Option<&'static str>,
}

/// Full-register moves between a physical register file and a stack slot.
#[derive(Clone)]
pub struct StackCopyAccess {
    pub class: crate::backend::regalloc::RegClassId,
    pub save: NativeIdentity,
    pub restore: NativeIdentity,
    pub source: &'static str,
    pub destination: &'static str,
    pub base: &'static str,
    pub displacement: &'static str,
}

/// Native instructions for parallel copies with overlapping physical registers.
#[derive(Clone)]
pub struct ParallelCopyStack {
    pub slot_size: u32,
    pub accesses: Vec<StackCopyAccess>,
}

/// The native jump and boolean register class used to finalize CFG branches.
#[derive(Clone)]
pub struct NativeBranches {
    pub jump: SymbolInstruction,
    pub condition_class: crate::backend::regalloc::RegClassId,
}

/// The native address instruction used to form stack slot addresses.
#[derive(Clone)]
pub struct StackAddress {
    pub store: NativeIdentity,
    pub load: NativeIdentity,
    pub kind: NativeIdentity,
    pub destination: &'static str,
    pub base: &'static str,
    pub displacement: &'static str,
}

/// A selectable code-generation / simulation target.
///
/// Tools obtain one of these from a registry keyed by `--march`/`--mcpu` and
/// drive it uniformly, so adding a backend is a matter of implementing this
/// trait and registering it.
pub trait TargetMachine {
    /// Canonical target name (e.g. `riscv64`, `arm64`).
    fn name(&self) -> &'static str;

    /// Embedded instruction semantics for hardware model checking.
    fn model_check_target(&self) -> Option<ModelCheckTarget> {
        None
    }

    /// Register the dialects this target needs into `context`.
    ///
    /// Implementations must register the shared `asm` dialect alongside their
    /// own machine dialect so parsing and lowering have everything they need.
    fn register_dialects(&self, context: &Context);

    /// The instruction-selection pass, nested under each function.
    fn isel_pass(&self, context: &Context) -> InstructionSelectPass;

    /// Build-time SMT-verified complementary conditional branch pairs `(op_a, op_b)`.
    fn branch_inverses(&self) -> &'static [crate::backend::isel::BranchInversePair] {
        &[]
    }

    /// Behavior-synthesized target helper instructions derived from TMDL.
    fn target_helpers(&self) -> Option<&'static crate::backend::isel::TargetHelpers> {
        None
    }

    /// The native return instruction selected during ABI finalization.
    fn native_return(&self) -> Option<NativeIdentity> {
        None
    }

    /// Instructions for calls whose arguments all fit in registers.
    fn native_call(&self, _context: &Context) -> Option<NativeCall> {
        None
    }

    /// Stack transfer instructions for overlapping parallel copies.
    fn parallel_copy_stack(&self) -> Option<ParallelCopyStack> {
        None
    }

    /// Native control-flow instructions for this target.
    fn native_branches(&self) -> Option<NativeBranches> {
        None
    }

    /// Native stack slot address calculation for this target.
    fn stack_address(&self) -> Option<StackAddress> {
        None
    }

    /// Extend a narrow return value into its ABI register view.
    fn return_extension(
        &self,
        _class: crate::backend::regalloc::RegClassId,
        _signed: bool,
    ) -> Option<(RegisterCopy, crate::backend::PhysReg)> {
        None
    }

    /// A native copy of a value in this register class.
    fn register_copy(&self, _class: crate::backend::regalloc::RegClassId) -> Option<RegisterCopy> {
        None
    }

    /// The target's register file description. Beyond register allocation this
    /// also tells the simulator which register classes share a physical file
    /// (e.g. AArch64 `GPR`/`GPRsp`), so a value written through one class is
    /// visible through the other.
    fn register_info(&self) -> RegisterInfo;

    /// How this target lays data out, as a [`tir::LAYOUT_SPEC`] spec. It applies
    /// where the IR itself declares no layout, so a module carrying its own
    /// [`layout.spec`](tir::LAYOUT_SPEC) always wins. `None` for a target that
    /// does not describe its layout yet.
    fn data_layout(&self, _context: &tir::Context) -> Option<ExprId> {
        None
    }

    /// This target's hardware description, as a [`tir::TARGET_ENV`] spec, with
    /// the same precedence as [`data_layout`](Self::data_layout).
    fn target_env(&self, _context: &tir::Context) -> Option<ExprId> {
        None
    }

    /// Integer load/store sizes legal at byte alignment, in bytes.
    fn unaligned_scalar_bytes(&self) -> &'static [u32] {
        &[1]
    }

    /// Additional unaligned load/store widths for copying opaque bits, in bytes.
    /// These widths need not support scalar integer arithmetic.
    fn unaligned_copy_bytes(&self) -> &'static [u32] {
        &[]
    }

    fn abis(&self) -> &'static [crate::backend::abi::AbiInfo] {
        &[]
    }

    fn abi(&self) -> &'static crate::backend::abi::AbiInfo {
        self.abis()
            .first()
            .unwrap_or_else(|| panic!("target declares no ABI"))
    }

    /// An assembly parser for this target's textual `.s`/`.S` syntax.
    fn asm_parser(&self, context: &Context) -> AsmParser;

    /// A cycle-approximate machine model by name, or `None` if this target has no
    /// model under that name compatible with the selected features. Names are
    /// globally unique (e.g. `rv64-ooo`).
    fn machine_model(&self, name: &str) -> Option<MachineModel>;

    /// The selectable machine names compatible with the selected features (for
    /// help text / diagnostics).
    fn machines(&self) -> Vec<&'static str>;

    /// The machine implied by `--mcpu`, used as the default model when a tool
    /// needs one and no explicit machine was selected.
    fn default_machine(&self) -> Option<&str> {
        None
    }

    /// TMDL ISA parameter values (e.g. RISC-V `XLEN`) resolved from the selected
    /// features. Simulators install these so instruction behaviors referencing
    /// `self.PARAM` execute with the selected ISA's value.
    fn isa_params(&self) -> Vec<(&'static str, i64)>;

    /// Architectural width in bits of each register class under the selected
    /// features (e.g. RISC-V `GPR` is 32 bits wide on rv32, 64 on rv64).
    fn register_widths(&self) -> Vec<(&'static str, u32)>;

    /// Sub-register views departing from the default (bit offset 0, zero-extending
    /// writes): x86 8/16-bit classes merge into their storage and the high-byte
    /// classes sit at bit 8. Simulators install these so narrow writes preserve
    /// the untouched bits of the enclosing register.
    fn register_views(&self) -> Vec<(&'static str, crate::backend::regalloc::RegisterView)> {
        vec![]
    }

    /// The ISA (or ABI, when `prefer_abi`) name of a register given its class and
    /// encoding index — the inverse of the asm parser, for printing `x1`/`ra`
    /// instead of the raw `(class, index)`. `None` if the class/index is unknown.
    fn register_name(&self, class: &str, index: u16, prefer_abi: bool) -> Option<String>;

    /// Registers backed by hardware performance counters under the selected
    /// features, as `(class, index, counter)`. Simulators route reads of these
    /// registers to their counters instead of the register file.
    fn counter_registers(&self) -> Vec<(&'static str, u16, crate::backend::PerfCounter)> {
        vec![]
    }

    /// Object-format parameters (ELF machine/class/relocations), or `None`
    /// if this target cannot emit object files yet.
    fn object_format(&self) -> Option<ObjectFormatInfo> {
        None
    }

    /// The machine-code decoder (bytes → op) that lets the simulator execute a
    /// raw ELF image, or `None` if this target has no decoder yet.
    fn instruction_decoder(&self) -> Option<crate::backend::InstructionDecoder> {
        None
    }

    /// Registers that read as a hardwired zero (e.g. AArch64 `xzr`). The
    /// simulator zeroes these on read, so a value stored in an aliasing slot
    /// (e.g. `sp` sharing a file index with `xzr`) never leaks through.
    fn hardwired_zero_registers(&self) -> &'static [(&'static str, u16)] {
        &[]
    }

    /// Static TMDL metadata for every instruction in this target dialect.
    fn instruction_infos(&self) -> &'static [&'static crate::backend::InstrInfo] {
        &[]
    }

    /// Parse target-specific assembly text into a module, for pseudo-ISAs whose
    /// syntax the shared flat assembler cannot represent (e.g. PTX kernels with
    /// typed register declarations, parameter lists, predication and labels).
    /// `None` (the default) means the target uses the shared [`AsmParser`] via
    /// [`asm_parser`](Self::asm_parser).
    fn parse_asm_text(
        &self,
        context: &Context,
        text: &str,
    ) -> Option<Result<crate::builtin::ModuleOp, String>> {
        let _ = (context, text);
        None
    }

    /// Print a module as target-specific assembly text, the counterpart of
    /// [`parse_asm_text`](Self::parse_asm_text). `None` (the default) means the
    /// target uses the shared [`crate::backend::AsmPrinter`], whose syntax comes from each
    /// instruction's `InstrInfo`.
    fn print_asm_text(
        &self,
        context: &Context,
        module: &crate::builtin::ModuleOp,
    ) -> Option<Result<String, String>> {
        let _ = (context, module);
        None
    }
}

/// A target made selectable by `--march`/`--mcpu`.
///
/// Backends contribute entries with [`crate::register_target!`]; tools resolve targets
/// purely through this registry, so adding a backend never requires touching
/// `tir-mc` or `isasim`.
pub struct TargetInfo {
    /// Canonical names this backend answers to, for help text and diagnostics.
    pub canonical_names: &'static [&'static str],
    /// Parse a `--march`/`--mcpu`/`--mattr` triple, returning a target if this
    /// backend owns it.
    pub select: SelectFn,
}

/// Parses a `--march`/`--mcpu`/`--mattr` triple into a target. `Ok(None)` means
/// the march string belongs to another backend; `Err` means this backend owns
/// the march but the combination is invalid (unknown extension, incompatible
/// CPU, ...).
pub type SelectFn = fn(
    march: &str,
    mcpu: Option<&str>,
    mattr: Option<&str>,
    mabi: Option<&str>,
) -> Result<Option<Box<dyn TargetMachine>>, String>;

/// Link-time registry of every target reachable in the final binary.
#[distributed_slice]
pub static TARGETS: [TargetInfo];

/// Resolve a `--march`/`--mcpu`/`--mattr` triple to a target.
pub fn select_target(
    march: &str,
    mcpu: Option<&str>,
    mattr: Option<&str>,
) -> Result<Box<dyn TargetMachine>, String> {
    select_target_with_abi(march, mcpu, mattr, None)
}

pub fn select_target_with_abi(
    march: &str,
    mcpu: Option<&str>,
    mattr: Option<&str>,
    mabi: Option<&str>,
) -> Result<Box<dyn TargetMachine>, String> {
    for t in TARGETS.iter() {
        if let Some(target) = (t.select)(march, mcpu, mattr, mabi)? {
            return Ok(target);
        }
    }
    Err(format!(
        "unknown target '{march}' (supported: {})",
        supported_targets().join(", ")
    ))
}

/// Canonical names accepted by [`select_target`], sorted and de-duplicated.
pub fn supported_targets() -> Vec<&'static str> {
    let mut names: Vec<_> = TARGETS
        .iter()
        .flat_map(|t| t.canonical_names.iter().copied())
        .collect();
    names.sort_unstable();
    names.dedup();
    names
}

/// Register a target backend so the tools can select it.
///
/// `select` is a [`SelectFn`]; `names` lists the canonical spellings shown in
/// help and error text.
#[macro_export]
macro_rules! register_target {
    ($select:path, [$($name:expr),+ $(,)?]) => {
        const _: () = {
            #[$crate::linkme::distributed_slice($crate::backend::TARGETS)]
            #[linkme(crate = $crate::linkme)]
            static REGISTRATION: $crate::backend::TargetInfo = $crate::backend::TargetInfo {
                canonical_names: &[$($name),+],
                select: $select,
            };
        };
    };
}
