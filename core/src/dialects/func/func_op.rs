pub use super::generated::{FuncOp, FuncOpBuilder, ReturnOp, ReturnOpBuilder, func, r#return};

use crate::expr::ExprView;
use crate::symbol_table::{symbol_name_of, visibility_of};
use crate::{Callable, Context, Operation, Symbol, Terminator, TypeId, Visibility};

/// A λ definition named `name`, its `!fn` type read off the entry block of `body`.
pub fn lambda(
    context: &Context,
    name: &str,
    ret_type: TypeId,
    body: &crate::RegionHandle,
) -> FuncOpBuilder {
    let parameters: Vec<_> = body.ports().iter().map(crate::Value::ty).collect();
    FuncOpBuilder::new(context)
        .str(name)
        .ty(ret_type)
        .region(body.id())
        .result_type(crate::builtin::FnType::new(context, &parameters, ret_type))
}

impl Callable for FuncOp {
    fn body(&self) -> Option<crate::RegionId> {
        Some(self.body_region().id())
    }

    fn value(&self) -> crate::ValueId {
        self.fn_value()
    }

    fn params(&self) -> Vec<TypeId> {
        self.parameters().iter().map(crate::Value::ty).collect()
    }

    fn result(&self) -> TypeId {
        self.ret_type()
    }
}

impl FuncOp {
    pub fn sym_name(&self) -> String {
        match self.0.operand_view(0) {
            Some(ExprView::String(sym)) => self.0.context.resolve(sym),
            _ => String::new(),
        }
    }

    pub fn ret_type(&self) -> TypeId {
        match self.0.operand_view(1) {
            Some(ExprView::Type(ty)) => ty,
            _ => crate::builtin::UnitType::new(&self.0.context),
        }
    }

    pub fn body_region(&self) -> crate::RegionHandle {
        self.0.context.get_region(self.0.regions()[0])
    }

    pub fn body(&self) -> crate::BlockHandle {
        let entry = self.body_region().entry_block();
        self.0.context.get_block(entry)
    }

    pub fn parameters(&self) -> Vec<crate::Value> {
        self.body_region().value_arguments()
    }

    pub fn fn_value(&self) -> crate::ValueId {
        self.result()
    }

    pub fn has_result_address(&self) -> bool {
        matches!(
            self.0.meta_view("result_address"),
            Some(ExprView::Bool(true))
        )
    }

    pub fn argument_alignments(&self) -> Vec<u64> {
        super::argument_alignments(self)
    }

    pub fn noalias_arguments(&self) -> Vec<usize> {
        super::indexed_arguments(self, "noalias")
    }
}

impl Symbol for FuncOp {
    fn symbol_name(&self) -> String {
        symbol_name_of(self)
    }

    fn symbol_signature(&self) -> Option<Vec<TypeId>> {
        Some(self.parameters().iter().map(crate::Value::ty).collect())
    }

    fn symbol_result_type(&self) -> Option<TypeId> {
        Some(self.ret_type())
    }

    fn symbol_visibility(&self) -> Visibility {
        visibility_of(self)
    }

    fn is_definition(&self) -> bool {
        true
    }
}

crate::register_op_interface!(FuncOp, Callable, Symbol);

impl ReturnOp {
    pub fn returned_value(&self) -> Option<crate::ValueId> {
        self.value_operands().first().copied()
    }
}

impl Terminator for ReturnOp {}
crate::register_op_interface!(ReturnOp, Terminator);
