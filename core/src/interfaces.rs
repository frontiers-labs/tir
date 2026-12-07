//! Standard TIR operation interfaces.

use crate::ValueId;

pub trait Additive {}

pub trait Apply {
    fn callee(&self) -> ValueId;
    fn args(&self) -> std::ops::Range<usize>;
}

pub trait BranchGuard {
    fn guarded_successors(&self) -> Vec<(crate::BlockId, ValueId, bool)>;
}

pub trait BranchTerminator {
    fn successor_operands(&self) -> Vec<(crate::BlockId, Vec<ValueId>)>;
    fn successor_operand_slots(&self) -> Vec<(crate::BlockId, Vec<usize>)>;
}

pub trait Callable {
    fn body(&self) -> Option<crate::RegionId>;
    fn value(&self) -> ValueId;
    fn params(&self) -> Vec<crate::TypeId>;
    fn result(&self) -> crate::TypeId;
}

pub trait CaseGuard {
    fn selector(&self) -> ValueId;
    fn cases(&self) -> Vec<u64>;
}

pub trait Commutative {
    fn is_commutative(&self) -> bool {
        true
    }
}

pub trait Congruent {}

pub trait ConstantLike {
    fn constant_value(&self) -> crate::utils::APInt;
}

pub trait CountedLoop {
    fn lower_bound(&self) -> ValueId;
    fn upper_bound(&self) -> ValueId;
    fn step(&self) -> ValueId;
    fn induction(&self) -> Option<usize> {
        None
    }
}

pub trait ExitScope {
    fn exit_scope(&self) -> ExitScopeKind;
    fn label(&self) -> Option<String> {
        None
    }
}

pub trait Gamma {
    fn predicate_slot(&self) -> usize;
    fn predicate(&self) -> ValueId;
    fn arms(&self) -> Vec<crate::RegionId>;
    fn binding(&self) -> Binding;
    fn cases(&self) -> Vec<u64>;
    fn indexes_arms(&self) -> bool {
        let values = self.cases();
        values
            .into_iter()
            .enumerate()
            .all(|(index, value)| index as u64 == value)
    }
    fn arm_for(&self, bits: u64) -> usize {
        let values = self.cases();
        let len = values.len();
        values
            .into_iter()
            .position(|case| case == bits)
            .unwrap_or(len)
    }
}

pub trait Global {
    fn address(&self) -> ValueId;
    fn initializer(&self) -> Option<Vec<u8>>;
}

pub trait IntegerArithmetic {}

pub trait MemoryRead {
    fn read_location(&self) -> ValueId;
    fn read_value(&self) -> ValueId;
}

pub trait MemoryWrite {
    fn write_location(&self) -> ValueId;
    fn written_value(&self) -> ValueId;
}

pub trait NonLocalExit {
    fn target(&self) -> ExitTarget;
    fn values(&self) -> Vec<ValueId>;
}

pub trait OpCost {
    fn cost(&self) -> u32 {
        1
    }
}

pub trait PromotableAllocation {
    fn promoted_location(&self) -> ValueId;
}

/// An operation that produces its results and does nothing else.
pub trait PureInterface {}
pub use PureInterface as Pure;

pub trait ResourceEffects {
    fn resource_effects(&self) -> Vec<ResourceEffect>;
}

pub trait SameOperandAndResultType {}

pub trait Speculatable {
    fn is_speculatable(&self) -> bool {
        true
    }
}

pub trait Subtractive {}

pub trait Symbol {
    fn symbol_name(&self) -> String;
    fn symbol_signature(&self) -> Option<Vec<crate::TypeId>>;
    fn symbol_result_type(&self) -> Option<crate::TypeId>;
    fn symbol_visibility(&self) -> Visibility;
    fn is_definition(&self) -> bool;
}

pub trait Terminator {
    fn successors(&self) -> Vec<crate::BlockId> {
        Vec::new()
    }
}

pub trait Theta {
    fn predicate_slot(&self) -> usize;
    fn body(&self) -> crate::RegionId;
    fn binding(&self) -> Binding;
    fn predicate(&self) -> ValueId;
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Visibility {
    Public,
    Private,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ResourceAccess {
    Read,
    Change,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ResourceEffect {
    pub resource: crate::builtin::StateResource,
    pub access: ResourceAccess,
    pub observed: Vec<ValueId>,
    pub produced: Vec<ValueId>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Binding {
    pub operands: std::ops::Range<usize>,
    pub ports: std::ops::Range<usize>,
    pub continue_: std::ops::Range<usize>,
    pub exit: std::ops::Range<usize>,
    pub results: std::ops::Range<usize>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ExitTarget {
    InnermostLoop,
    InnermostSwitch,
    Label(String),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExitScopeKind {
    Loop,
    Switch,
}
