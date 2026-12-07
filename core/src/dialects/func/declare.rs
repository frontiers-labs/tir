pub use super::generated::{DeclareOp, DeclareOpBuilder, declare};

use crate::builtin::FnType;
use crate::expr::ExprView;
use crate::symbol_table::visibility_of;
use crate::{Callable, Context, InsertionPoint, Symbol, TypeId, Visibility};

impl Symbol for DeclareOp {
    fn symbol_name(&self) -> String {
        self.sym_name()
    }

    fn symbol_signature(&self) -> Option<Vec<TypeId>> {
        self.signature().map(|(params, _)| params)
    }

    fn symbol_result_type(&self) -> Option<TypeId> {
        self.signature().map(|(_, ret)| ret)
    }

    fn symbol_visibility(&self) -> Visibility {
        visibility_of(self)
    }

    fn is_definition(&self) -> bool {
        false
    }
}

impl Callable for DeclareOp {
    fn body(&self) -> Option<crate::RegionId> {
        None
    }

    fn value(&self) -> crate::ValueId {
        self.fn_value()
    }

    fn params(&self) -> Vec<TypeId> {
        self.signature()
            .expect("a declaration's result is a function type")
            .0
    }

    fn result(&self) -> TypeId {
        self.signature()
            .expect("a declaration's result is a function type")
            .1
    }
}

crate::register_op_interface!(DeclareOp, Symbol, Callable);

impl DeclareOp {
    pub fn sym_name(&self) -> String {
        match self.0.operand_view(0) {
            Some(ExprView::String(sym)) => self.0.context.resolve(sym),
            _ => String::new(),
        }
    }

    pub fn fn_value(&self) -> crate::ValueId {
        self.result()
    }

    fn signature(&self) -> Option<(Vec<TypeId>, TypeId)> {
        FnType::signature_of(&self.0.context.clone(), self.fn_value())
    }
}

pub fn declare_op(
    context: &Context,
    name: &str,
    ret: TypeId,
    args: &[TypeId],
    insertion: InsertionPoint,
) -> DeclareOp {
    DeclareOpBuilder::new(context)
        .str(name)
        .result_type(FnType::new(context, args, ret))
        .build(insertion)
}
