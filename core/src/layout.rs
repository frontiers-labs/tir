//! Layouts: the size, alignment and field offsets of a type under the spec in
//! scope at an operation.

use std::collections::HashSet;
use std::sync::Arc;

pub use crate::dialects::layout::*;

use crate::builtin::{AggregateType, FloatType, NamedType, TypeDefOp};
use crate::expr::{ExprId, ExprView};
use crate::{Context, OpId, SymbolTable, TypeId};

/// The metadata key carrying a layout spec.
pub const LAYOUT_SPEC: &str = "layout.spec";

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Endianness {
    Little,
    Big,
}

/// A type's layout, in bits.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Layout {
    pub size: u64,
    pub align: u64,
    pub preferred: u64,
    /// The offset of each field, for an aggregate.
    pub fields: Vec<u64>,
}

/// The layout in scope at an operation, and the module whose `type.def`s name types.
pub struct DataLayout {
    context: Context,
    spec: Arc<LayoutSpec>,
    symbols: Option<SymbolTable>,
}

impl DataLayout {
    fn new(context: &Context, spec: Arc<LayoutSpec>, module: Option<OpId>) -> Self {
        Self {
            context: context.clone(),
            spec,
            symbols: module.map(|module| SymbolTable::build(context, module)),
        }
    }

    pub fn for_op(context: &Context, op: OpId) -> Option<Self> {
        let scopes = enclosing_scopes(context, op)?;
        let scope = scopes.spec?;
        let spec = Arc::new(scoped_spec(context, scope));
        Some(Self::new(context, spec, scopes.module))
    }

    pub fn for_instance(context: &Context, instance: &crate::OpHandle) -> Option<Self> {
        Self::for_op(context, instance.id).or_else(|| {
            let expr = instance.meta_value(LAYOUT_SPEC)?;
            let spec = LayoutSpec::from_expr(context, expr)?;
            Some(Self::new(context, Arc::new(spec), None))
        })
    }

    pub fn for_op_with_default(
        context: &Context,
        op: OpId,
        default: Option<ExprId>,
    ) -> Option<Self> {
        let Some(default_spec) = default.and_then(|e| LayoutSpec::from_expr(context, e)) else {
            return Self::for_op(context, op);
        };
        let mut spec = default_spec;
        let scopes = enclosing_scopes(context, op);
        let module = scopes.as_ref().and_then(|scopes| scopes.module);
        if let Some(scope) = scopes.and_then(|scopes| scopes.spec) {
            spec.merge(&scoped_spec(context, scope));
        }
        Some(Self::new(context, Arc::new(spec), module))
    }

    pub fn from_expr(context: &Context, expr: ExprId) -> Option<Self> {
        let spec = LayoutSpec::from_expr(context, expr)?;
        Some(Self::new(context, Arc::new(spec), None))
    }

    pub fn endianness(&self) -> Option<Endianness> {
        let expr = self.spec.option("endianness")?;
        match self.context.view().expr(expr) {
            ExprView::String(sym) => match self.context.resolve(sym).as_str() {
                "little" => Some(Endianness::Little),
                "big" => Some(Endianness::Big),
                _ => None,
            },
            _ => None,
        }
    }

    pub fn stack_alignment(&self) -> Option<u32> {
        self.number("stack_align")
    }

    pub fn cache_line(&self) -> Option<u32> {
        self.number("cache_line")
    }

    fn number(&self, key: &str) -> Option<u32> {
        let expr = self.spec.option(key)?;
        match self.context.view().expr(expr) {
            ExprView::Int(n) => u32::try_from(n).ok(),
            _ => None,
        }
    }

    pub fn to_expr(&self) -> ExprId {
        self.spec.to_expr(&self.context)
    }

    pub fn pointer_size(&self) -> Option<u32> {
        let terms = self.context.terms();
        let (size, _, _) = self
            .spec
            .entry_layout(terms, crate::ptr::opaque_pointer(terms))?;
        u32::try_from(size).ok()
    }

    pub fn index_width(&self) -> Option<u32> {
        self.number("index").or_else(|| self.pointer_size())
    }

    pub fn layout_of(&self, mut ty: TypeId) -> Option<Layout> {
        let terms = self.context.terms();
        let mut seen = HashSet::new();
        let mut alignments = Vec::new();
        let (mut size, mut align, mut preferred) = loop {
            if let Some(layout) = self.spec.entry_layout(terms, ty) {
                break layout;
            }
            if !seen.insert(ty) {
                return None;
            }
            let named = NamedType::view(terms, ty)?;
            let definition = self.definition(named.name())?;
            if let Some(align) = definition.align() {
                alignments.push(align);
            }
            ty = definition.expand(named.args())?;
            if definition.packed() {
                ty = AggregateType::packed(terms, ty)?;
            }
        };
        for requested in alignments.into_iter().rev() {
            align = align.max(requested);
            preferred = preferred.max(requested);
            size = align_to(size, align)?;
        }
        Some(Layout {
            size,
            align,
            preferred,
            fields: vec![],
        })
    }

    pub fn size_in_bits(&self, ty: TypeId) -> Option<u32> {
        u32::try_from(self.layout_of(ty)?.size).ok()
    }

    pub fn abi_alignment(&self, ty: TypeId) -> Option<u32> {
        u32::try_from(self.layout_of(ty)?.align).ok()
    }

    pub fn preferred_alignment(&self, ty: TypeId) -> Option<u32> {
        u32::try_from(self.layout_of(ty)?.preferred).ok()
    }

    pub fn get(&self, key: &str) -> Option<ExprId> {
        self.spec.option(key)
    }

    fn definition(&self, name: &str) -> Option<TypeDefOp> {
        self.symbols.as_ref()?.type_definition(&self.context, name)
    }
}

struct Scopes {
    module: Option<OpId>,
    spec: Option<OpId>,
}

fn enclosing_scopes(context: &Context, op: OpId) -> Option<Scopes> {
    let view = context.view();
    if !view.has_operation(op) {
        return None;
    }
    let mut scopes = Scopes {
        module: None,
        spec: None,
    };
    let mut current = Some(op);
    while let Some(id) = current {
        let handle = context.get_op(id);
        if scopes.spec.is_none() && handle.meta_value(LAYOUT_SPEC).is_some() {
            scopes.spec = Some(id);
        }
        if scopes.module.is_none() && handle.is::<crate::builtin::ModuleOp>() {
            scopes.module = Some(id);
        }
        if scopes.module.is_some() && scopes.spec.is_some() {
            break;
        }
        current = view.parent_op(id);
    }
    Some(scopes)
}

fn scoped_spec(context: &Context, scope: OpId) -> LayoutSpec {
    let view = context.view();
    let mut scopes = vec![];
    let mut current = Some(scope);
    while let Some(id) = current {
        if let Some(expr) = context.get_op(id).meta_value(LAYOUT_SPEC)
            && let Some(spec) = LayoutSpec::from_expr(context, expr)
        {
            scopes.push(spec);
        }
        current = view.parent_op(id);
    }
    let mut resolved = LayoutSpec::new();
    while let Some(inner) = scopes.pop() {
        resolved.merge(&inner);
    }
    resolved
}

fn class_type(context: &Context, class: &str) -> Option<TypeId> {
    if class == "p" {
        return Some(crate::ptr::opaque_pointer(context.terms()));
    }
    if let Some(width) = class.strip_prefix('i').and_then(|width| width.parse().ok()) {
        return Some(context.terms().int(width));
    }
    FloatType::named(context, class)
}

/// Builds a [`LAYOUT_SPEC`] metadata expression describing a target's ABI layout.
pub fn data_layout_spec(
    context: &Context,
    endianness: Endianness,
    stack_alignment: u32,
    types: &[(&str, u32, u32)],
) -> ExprId {
    let order = match endianness {
        Endianness::Little => "little",
        Endianness::Big => "big",
    };
    let order_sym = context.intern(order);
    let order_expr = context.expr(ExprView::String(order_sym));
    let align_expr = context.expr(ExprView::Int(i64::from(stack_alignment)));
    let cache_expr = context.expr(ExprView::Int(64));
    let mut spec = LayoutSpec::new()
        .with_option("endianness", order_expr)
        .with_option("stack_align", align_expr)
        .with_option("cache_line", cache_expr);
    for (class, size, abi) in types {
        let ty =
            class_type(context, class).unwrap_or_else(|| panic!("unknown scalar class '{class}'"));
        spec = spec.with_type(ty, u64::from(*size), u64::from(*abi));
    }
    spec.to_expr(context)
}
