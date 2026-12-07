use tir::{
    Context, Ctor, ExitScope, ExitScopeKind, ExitTarget, ExprView, Kind, NonLocalExit, Operation,
    Terminator, Terms, TypeCtor, TypeId, TypeSpelling, dialect,
};
use tir_symbolic::term::{no_carrier, valid};

include!(concat!(env!("OUT_DIR"), "/cir.rs"));

pub mod ops {
    pub use super::{
        BreakOp, ConditionOp, ContinueOp, DoOp, ForOp, VaArgOp, VaEndOp, VaStartOp, WhileOp,
        YieldOp, r#break, condition, r#continue, r#do, r#for, va_arg, va_end, va_start, r#while,
        r#yield,
    };
}

dialect! {
    CirDialect {
        name: "cir",
        operations: [
            VaStartOp,
            VaArgOp,
            VaEndOp,
            ForOp,
            WhileOp,
            DoOp,
            ConditionOp,
            YieldOp,
            BreakOp,
            ContinueOp,
        ],
        types: [VarArgsType, VaListType],
    }
}

macro_rules! unit_type {
    ($name:ident, $ctor:ident, $mnemonic:literal, $variadic_tail:literal, $doc:literal) => {
        static $ctor: Ctor = Ctor::new(TypeCtor {
            dialect: "cir",
            name: $mnemonic,
            params: &[],
            kind: Kind::Data,
            validate: valid,
            carrier: no_carrier,
        });

        #[doc = $doc]
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        pub struct $name;

        impl $name {
            #[allow(clippy::new_ret_no_self)]
            pub fn new(context: &Context) -> TypeId {
                context
                    .terms()
                    .intern($ctor.id(context), vec![])
                    .expect($mnemonic)
            }

            pub fn view(terms: &impl AsRef<Terms>, ty: TypeId) -> Option<Self> {
                $ctor.is(terms, ty).then_some(Self)
            }

            pub fn spelling(terms: &Terms) -> TypeSpelling {
                TypeSpelling {
                    ctor: $ctor.id(terms),
                    keys: &[$mnemonic],
                    parse: |_, _, context| Ok(Self::new(context)),
                    print: |_, _, fmt| fmt.write(concat!("cir.", $mnemonic)),
                    variadic_tail: $variadic_tail,
                }
            }
        }
    };
}

unit_type!(
    VarArgsType,
    VARARGS,
    "varargs",
    true,
    "The tail of a variadic signature, written `!cir.varargs`."
);
unit_type!(
    VaListType,
    VA_LIST,
    "va_list",
    false,
    "A C `va_list`, written `!cir.va_list`."
);

impl ExitScope for ForOp {
    fn exit_scope(&self) -> ExitScopeKind {
        ExitScopeKind::Loop
    }

    fn label(&self) -> Option<String> {
        loop_label(self)
    }
}
tir::register_op_interface!(ForOp, ExitScope);

impl ExitScope for WhileOp {
    fn exit_scope(&self) -> ExitScopeKind {
        ExitScopeKind::Loop
    }

    fn label(&self) -> Option<String> {
        loop_label(self)
    }
}
tir::register_op_interface!(WhileOp, ExitScope);

impl ExitScope for DoOp {
    fn exit_scope(&self) -> ExitScopeKind {
        ExitScopeKind::Loop
    }

    fn label(&self) -> Option<String> {
        loop_label(self)
    }
}
tir::register_op_interface!(DoOp, ExitScope);

impl Terminator for ConditionOp {}
tir::register_op_interface!(ConditionOp, Terminator);

impl Terminator for YieldOp {}
tir::register_op_interface!(YieldOp, Terminator);

impl Terminator for BreakOp {}
impl NonLocalExit for BreakOp {
    fn target(&self) -> ExitTarget {
        exit_target(self)
    }

    fn values(&self) -> Vec<tir::ValueId> {
        Vec::new()
    }
}
tir::register_op_interface!(BreakOp, Terminator, NonLocalExit);

impl Terminator for ContinueOp {}
impl NonLocalExit for ContinueOp {
    fn target(&self) -> ExitTarget {
        exit_target(self)
    }

    fn values(&self) -> Vec<tir::ValueId> {
        Vec::new()
    }
}
tir::register_op_interface!(ContinueOp, Terminator, NonLocalExit);

fn loop_label(op: &impl Operation) -> Option<String> {
    let handle = op.handle();
    match handle.meta_view("label")? {
        ExprView::String(sym) => Some(handle.context.resolve(sym)),
        _ => None,
    }
}

fn exit_target(op: &impl Operation) -> ExitTarget {
    match loop_label(op) {
        Some(label) => ExitTarget::Label(label),
        None => ExitTarget::InnermostLoop,
    }
}
