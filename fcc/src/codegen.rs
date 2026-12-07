//! Lowers the C [`crate::ast`] to TIR using the `builtin` and `ptr` dialects.
//!
//! The lowering is intentionally memory-based (the unoptimised, "no memory
//! SSA" shape a C frontend emits before any promotion pass): every parameter and
//! local lives in a stack slot produced by `ptr.alloca`, reads become
//! `ptr.load` and writes become `ptr.store`. Arithmetic uses the `builtin`
//! integer ops; C-only literals and variadic markers use the local `cir` dialect.
//!
//! Loops are emitted as `cir` loop ops, which keep the source shape — condition,
//! step and body in regions of their own — for the `raise-loops` pass to read.
//! Everything else is a flat graph of blocks and branches for `restructure` to
//! raise, and so is a whole function holding a label or a `return` under a loop:
//! both name edges a loop region cannot carry.

use std::collections::{BTreeMap, HashMap, HashSet};

use tir::NodeId;
use tir::builtin::{
    FloatType, FnType, IntegerType, ModuleOp, NamedType, TupleType, UnitType, ops as b,
};
use tir::func::ops as func_ops;
use tir::ptr::PtrType;
use tir::{Context, ExprId, ExprView, Operation, TypeId, ValueId};

use crate::ast::*;
use crate::cir::VarArgsType;
use crate::diagnostics::{Diagnostic, EmptyTranslationUnit, UnsupportedConstruct};
use crate::lexer::decode_c_escapes;
use crate::sema::{EntityId, QualType, TypeKind, TypedAst};

mod abi;
mod calls;
mod control;
mod data;
mod expressions;
mod initializers;
mod scalar;

pub use data::lower_data;

use abi::{
    AbiParameter, AbiPiece, AbiReturn, Signature, abi_storage_layout, classify_function_type,
    lower_signature,
};
use initializers::constant_initializer_data;

/// Where a `break` or a `continue` leaves the innermost construct that owns it.
#[derive(Clone)]
enum ExitTarget {
    /// A block of the region being emitted: a `switch` break, or any exit of a
    /// function lowered flat.
    Block(tir::BlockHandle),
    /// The enclosing `cir` loop op, left through `cir.break` or `cir.continue`.
    Loop,
}

/// A local variable: the pointer to its stack slot and the slot's element type.
#[derive(Clone, Copy)]
struct Slot {
    ptr: ValueId,
    elem: TypeId,
}

#[derive(Clone)]
struct Global {
    name: String,
    elem: TypeId,
}

struct ConstantData {
    bytes: Vec<u8>,
    relocations: Vec<DataRelocation>,
}

struct DataRelocation {
    offset: u64,
    symbol: String,
    addend: i64,
    width: u64,
}

enum SwitchItem {
    Case(i64),
    Default,
    Statement(NodeId),
}

#[derive(Clone, Copy)]
enum LoweredExpr {
    Value(ValueId),
    Address { ptr: ValueId, elem: TypeId },
}

/// The λ and δ values of the module, populated from top-level definitions
/// before function bodies lower. An undeclared external named inside a body
/// gets its declaration at the end of the module on first use.
struct Symbols {
    module_body: tir::BlockHandle,
    by_name: HashMap<String, ValueId>,
}

impl Symbols {
    fn new(module_body: tir::BlockHandle) -> Self {
        Self {
            module_body,
            by_name: HashMap::new(),
        }
    }

    fn define(&mut self, name: &str, value: ValueId) {
        self.by_name.entry(name.to_string()).or_insert(value);
    }

    fn data(&mut self, context: &Context, name: &str) -> ValueId {
        if let Some(&value) = self.by_name.get(name) {
            return value;
        }
        let declaration = b::global_external(context, name).build(self.module_body.end());
        let value = declaration.address();
        self.by_name.insert(name.to_string(), value);
        value
    }

    fn function(&mut self, context: &Context, name: &str, signature: &Signature) -> ValueId {
        if let Some(&value) = self.by_name.get(name) {
            return value;
        }
        let declaration = func_ops::declare_op(
            context,
            name,
            signature.ret.ty,
            &signature.argument_types(context),
            self.module_body.end(),
        );
        let value = declaration.fn_value();
        self.by_name.insert(name.to_string(), value);
        value
    }
}

struct FnCodegen<'a> {
    context: &'a Context,
    symbols: &'a mut Symbols,
    typed: &'a TypedAst,
    ast: &'a Ast,
    builder: tir::BlockHandle,
    locals: HashMap<EntityId, Slot>,
    globals: &'a HashMap<EntityId, Global>,
    /// The `.rodata` symbol each string literal of the unit is stored under.
    strings: &'a BTreeMap<String, String>,
    signatures: &'a HashMap<EntityId, Signature>,
    return_abi: &'a AbiReturn,
    indirect_return: Option<ValueId>,
    /// `main` alone returns 0 when control reaches its closing brace.
    is_main: bool,
    terminated: bool,
    return_slot: Option<Slot>,
    /// The type a `return` converts its value to, for a function returning one.
    result_type: Option<QualType>,
    /// The region the lowering appends blocks to: the function body, or a region
    /// of the `cir` loop op currently being emitted.
    region: tir::RegionId,
    /// The one block every `return` leaves through.
    exit_block: Option<tir::BlockHandle>,
    /// The block each label names, created the first time it is mentioned.
    label_blocks: HashMap<String, tir::BlockHandle>,
    /// Whether this function's loops become `cir` loop ops.
    structured_loops: bool,
    /// Where a `break` and a `continue` leave the innermost construct that owns
    /// them.
    break_targets: Vec<ExitTarget>,
    continue_targets: Vec<ExitTarget>,
    /// Lowered values in the expression subtree currently being emitted. The AST
    /// is a DAG, so shared children reuse their first lowering.
    values: HashMap<NodeId, LoweredExpr>,
}

pub fn codegen(context: &Context, typed: &TypedAst) -> Result<ModuleOp, Diagnostic> {
    let ast = typed.ast();
    let module = context
        .get_op(typed.layouts().module().id())
        .as_op::<ModuleOp>()
        .expect("sema's module is a module");

    let root = ast.root().ok_or_else(EmptyTranslationUnit::new)?;
    let mut items = Vec::new();
    for item in ast.children(root) {
        if ast.get_node(item).kind == AstKind::DeclGroup {
            items.extend(ast.children(item));
        } else {
            items.push(item);
        }
    }
    let mut signatures = HashMap::new();
    let mut symbols = Symbols::new(module.body());
    let mut globals = HashMap::new();
    let mut global_strings = BTreeMap::new();
    let mut defined_functions = HashSet::new();
    let mut declared_functions = HashSet::new();
    let mut internal_functions = HashSet::new();
    let mut internal_globals = HashSet::new();
    // Entities already given storage: an initialized definition claims the
    // object outright, and repeated tentative definitions reserve it once.
    let mut reserved_globals = HashSet::new();
    // Objects this unit gives storage to, and those it only names.
    let mut defined_globals = HashSet::new();
    let mut declared_globals = HashSet::new();
    // Every string literal of the unit is one `.rodata` symbol, whether an
    // initializer or a function body names it.
    for &item in &items {
        for node in ast.preorder(item) {
            check_codegen_layout(typed, node)?;
            let Some(AstLeaf::String(value)) = ast.get_leaf_data(node) else {
                continue;
            };
            let next = global_strings.len();
            global_strings
                .entry(value.clone())
                .or_insert_with(|| format!(".L.str{next}"));
        }
    }
    for &item in &items {
        match ast.get_node(item).kind {
            AstKind::Prototype | AstKind::Function => {
                let (entity, sig) = lower_signature(context, typed, item)?;
                if ast.get_node(item).kind == AstKind::Function {
                    defined_functions.insert(entity);
                }
                if let Some(AstLeaf::Function {
                    is_static: true, ..
                }) = ast.get_leaf_data(item)
                {
                    internal_functions.insert(entity);
                }
                signatures.insert(entity, sig);
            }
            AstKind::Global => {
                let AstLeaf::Global {
                    name,
                    is_extern,
                    is_static,
                    ..
                } = ast.get_leaf_data(item).unwrap()
                else {
                    unreachable!("global node carries a global payload");
                };
                if ast.children(item).next().is_some() {
                    reserved_globals.insert(node_entity(typed, item));
                }
                if !*is_extern || ast.children(item).next().is_some() {
                    defined_globals.insert(node_entity(typed, item));
                }
                if *is_static {
                    internal_globals.insert(node_entity(typed, item));
                }
                globals.insert(
                    node_entity(typed, item),
                    Global {
                        name: name.clone(),
                        elem: lower_type(context, typed, node_type(typed, item)),
                    },
                );
            }
            AstKind::RecordDecl | AstKind::EnumDecl | AstKind::Typedef | AstKind::Attribute => {}
            _ => return Err(unsupported(ast, item, "top-level item".to_string())),
        }
    }

    for (value, name) in &global_strings {
        let mut bytes = decode_c_escapes(value).into_bytes();
        bytes.push(0);
        let private_sym = context.intern("private");
        let rodata_sym = context.intern(".rodata");
        let global = b::global_bytes(context, name, bytes, 1)
            .meta(
                "sym_visibility",
                context.expr(ExprView::String(private_sym)),
            )
            .meta("section", context.expr(ExprView::String(rodata_sym)))
            .build(module.body().end());
        symbols.define(name, global.address());
    }

    let mut functions = Vec::new();
    for item in items {
        match ast.get_node(item).kind {
            AstKind::Prototype => {
                let AstLeaf::Function { name, .. } = ast.get_leaf_data(item).unwrap() else {
                    unreachable!("prototype node carries a function payload");
                };
                let entity = node_entity(typed, item);
                // A symbol is named once however many times C declares it: the
                // definition already declares it, and a repeated prototype
                // re-declares the same entity rather than overloading it.
                if defined_functions.contains(&entity) || !declared_functions.insert(entity) {
                    continue;
                }
                let sig = signatures.get(&entity).unwrap();
                let declaration = func_ops::declare_op(
                    context,
                    name,
                    sig.ret.ty,
                    &sig.argument_types(context),
                    module.body().end(),
                );
                symbols.define(name, declaration.fn_value());
            }
            AstKind::Function => {
                let AstLeaf::Function { name, .. } = ast.get_leaf_data(item).unwrap() else {
                    unreachable!("function node carries a function payload");
                };
                let entity = node_entity(typed, item);
                let signature = &signatures[&entity];
                let (func_op, region, param_ids) = create_function_shell(
                    context,
                    name,
                    signature,
                    internal_functions.contains(&entity),
                    module.body().end(),
                );
                symbols.define(name, func_op.fn_value());
                functions.push((item, func_op, region, param_ids));
            }
            AstKind::Global => {
                let AstLeaf::Global { is_extern, .. } = ast.get_leaf_data(item).unwrap() else {
                    unreachable!("global node carries a global payload");
                };
                let source_ty = node_type(typed, item);
                let (size, align) = source_type_layout(typed, source_ty);
                let entity = node_entity(typed, item);
                let global = &globals[&entity];
                let Some(initializer) = ast.children(item).next() else {
                    // An object this unit never defines is declared instead:
                    // references to it must still name a symbol of the module.
                    if *is_extern
                        && !defined_globals.contains(&entity)
                        && declared_globals.insert(entity)
                    {
                        let op =
                            b::global_external(context, &global.name).build(module.body().end());
                        symbols.define(&global.name, op.address());
                        continue;
                    }
                    // A tentative definition reserves storage only when no
                    // other declaration of the object defines it.
                    if !is_extern && reserved_globals.insert(entity) {
                        let mut definition = b::global_zero(context, &global.name, size, align);
                        if internal_globals.contains(&entity) {
                            let private_sym = context.intern("private");
                            definition = definition.meta(
                                "sym_visibility",
                                context.expr(ExprView::String(private_sym)),
                            );
                        }
                        let op = definition.build(module.body().end());
                        symbols.define(&global.name, op.address());
                    }
                    continue;
                };
                let Some(data) = constant_initializer_data(
                    typed,
                    &globals,
                    &global_strings,
                    source_ty,
                    initializer,
                ) else {
                    return Err(unsupported(
                        ast,
                        initializer,
                        "non-constant global initializer".to_string(),
                    ));
                };
                let mut definition = b::global_bytes(context, &global.name, data.bytes, align);
                if !data.relocations.is_empty() {
                    let reloc_ctor = context.intern("builtin.reloc");
                    let relocs: Box<[ExprId]> = data
                        .relocations
                        .into_iter()
                        .map(|relocation| {
                            let sym = context.intern(&relocation.symbol);
                            context.expr(ExprView::Term {
                                name: reloc_ctor,
                                args: Box::new([
                                    context.expr(ExprView::Int(relocation.offset as i64)),
                                    context.expr(ExprView::String(sym)),
                                    context.expr(ExprView::Int(relocation.addend)),
                                    context.expr(ExprView::Int(relocation.width as i64)),
                                ]),
                            })
                        })
                        .collect();
                    definition =
                        definition.meta("relocations", context.expr(ExprView::List(relocs)));
                }
                if internal_globals.contains(&entity) {
                    let private_sym = context.intern("private");
                    definition = definition.meta(
                        "sym_visibility",
                        context.expr(ExprView::String(private_sym)),
                    );
                }
                let op = definition.build(module.body().end());
                symbols.define(&global.name, op.address());
            }
            AstKind::RecordDecl | AstKind::EnumDecl | AstKind::Typedef | AstKind::Attribute => {}
            _ => unreachable!("top-level item was checked before emission"),
        }
    }
    for (item, func_op, region, param_ids) in functions {
        lower_function(
            context,
            typed,
            item,
            &func_op,
            region,
            &param_ids,
            &signatures,
            &globals,
            &global_strings,
            &mut symbols,
        )?;
    }
    b::module_end(context).build(module.body().end());
    Ok(module)
}

fn unsupported(ast: &Ast, node: NodeId, what: String) -> Diagnostic {
    UnsupportedConstruct::new(ast.get_node(node).span, what).into()
}

fn check_codegen_layout(typed: &TypedAst, node: NodeId) -> Result<(), Diagnostic> {
    let ast = typed.ast();
    let Some(info) = ast.get_annotation(node) else {
        return Ok(());
    };
    let types = typed.types();
    let aggregate_missing = |ty| missing_aggregate_layout(typed, ty);
    let signature_missing = |ty| {
        let ty = match types.kind(ty) {
            TypeKind::Pointer(pointee) => *pointee,
            _ => ty,
        };
        match types.kind(ty) {
            TypeKind::Function { ret, params, .. } => {
                aggregate_missing(*ret) || params.iter().copied().any(aggregate_missing)
            }
            _ => false,
        }
    };
    let missing = match ast.get_node(node).kind {
        AstKind::SizeofExpr | AstKind::SizeofType => info.constant.is_none(),
        AstKind::Function | AstKind::Prototype => info.ty.is_some_and(signature_missing),
        AstKind::String
        | AstKind::Var
        | AstKind::Deref
        | AstKind::Member
        | AstKind::Field
        | AstKind::Typedef
        | AstKind::RecordDecl => false,
        AstKind::Global
            if matches!(
                ast.get_leaf_data(node),
                Some(AstLeaf::Global {
                    is_extern: true,
                    ..
                })
            ) && ast.children(node).next().is_none() =>
        {
            false
        }
        AstKind::Call | AstKind::CallExpr => {
            info.call_designator_ty.is_some_and(signature_missing)
                || ast
                    .children(node)
                    .filter_map(|child| ast.get_annotation(child))
                    .filter_map(|arg| arg.conversions.last().copied().or(arg.ty))
                    .any(aggregate_missing)
        }
        _ => info.ty.is_some_and(aggregate_missing),
    };
    if missing {
        return Err(unsupported(
            ast,
            node,
            "a type with no declared ABI layout".into(),
        ));
    }
    Ok(())
}

fn missing_aggregate_layout(typed: &TypedAst, mut ty: QualType) -> bool {
    loop {
        match typed.types().kind(ty) {
            TypeKind::Array(element, Some(_)) => {
                if typed.type_layout(ty).is_none() {
                    return true;
                }
                ty = *element;
            }
            TypeKind::Array(_, None) => return true,
            TypeKind::Record(id) => {
                return typed.type_layout(ty).is_none() || typed.field_offsets(*id).is_none();
            }
            _ => return false,
        }
    }
}

fn lower_type(context: &Context, typed: &TypedAst, ty: QualType) -> TypeId {
    match typed.types().kind(ty) {
        TypeKind::Void => UnitType::new(context),
        TypeKind::Integer(_) => {
            IntegerType::new(context, u64::from(typed.integer_width(ty).unwrap()))
        }
        TypeKind::Pointer(_) | TypeKind::Array(_, _) => PtrType::opaque(context),
        TypeKind::Enum(_) => IntegerType::new(context, 32),
        TypeKind::Float => FloatType::f32(context),
        TypeKind::Double => FloatType::f64(context),
        TypeKind::Error | TypeKind::LongDouble | TypeKind::Function { .. } => {
            IntegerType::new(context, 64)
        }
        TypeKind::Record(id) => NamedType::new(context, &typed.record(*id).unwrap().name),
    }
}

fn source_type_layout(typed: &TypedAst, ty: QualType) -> (u64, u64) {
    typed.type_layout(ty).unwrap_or((1, 1))
}

fn node_type(typed: &TypedAst, node: NodeId) -> QualType {
    typed
        .ast()
        .get_annotation(node)
        .and_then(|info| info.ty)
        .expect("semantic analysis annotates codegen nodes")
}

fn converted_node_type(typed: &TypedAst, node: NodeId) -> QualType {
    let semantics = typed.ast().get_annotation(node).unwrap();
    semantics
        .conversions
        .last()
        .copied()
        .or(semantics.ty)
        .expect("semantic analysis annotates codegen nodes")
}

fn node_entity(typed: &TypedAst, node: NodeId) -> EntityId {
    typed
        .ast()
        .get_annotation(node)
        .and_then(|info| info.entity)
        .expect("semantic analysis resolves codegen names")
}

fn crosses_loop_boundary(ast: &Ast, statement: NodeId, in_loop: bool) -> bool {
    let kind = ast.get_node(statement).kind;
    match kind {
        AstKind::Goto | AstKind::Label => return true,
        AstKind::Return => return in_loop,
        _ => {}
    }
    let in_loop = in_loop || matches!(kind, AstKind::While | AstKind::DoWhile | AstKind::For);
    ast.children(statement)
        .any(|child| crosses_loop_boundary(ast, child, in_loop))
}

fn create_function_shell(
    context: &Context,
    name: &str,
    signature: &Signature,
    is_private: bool,
    insertion: tir::InsertionPoint,
) -> (func_ops::FuncOp, tir::RegionId, Vec<ValueId>) {
    // Entry block arguments carry the incoming parameter values; parameters are
    // the function node's leading children.
    let builder = context.builder();
    let mut param_values = Vec::new();
    if signature.ret.indirect {
        param_values.push(builder.create_value(PtrType::opaque(context), None));
    }
    for parameter in &signature.params {
        if parameter.grouped {
            let ty = TupleType::new(
                context,
                parameter.pieces.iter().map(|piece| piece.ty).collect(),
            );
            param_values.push(builder.create_value(ty, None));
        } else {
            param_values.extend(
                parameter
                    .pieces
                    .iter()
                    .map(|piece| builder.create_value(piece.ty, None)),
            );
        }
    }
    if signature.varargs {
        param_values.push(builder.create_value(VarArgsType::new(context), None));
    }
    let param_ids: Vec<ValueId> = param_values.iter().map(|v| v.id()).collect();

    let region = tir::RegionHandle::create(context);
    let block = tir::BlockHandle::create(context, param_values);
    region.add_block(block.id());

    let mut func_builder = func_ops::FuncOpBuilder::new(context)
        .str(name)
        .ty(signature.ret.ty)
        .region(region.id())
        .result_type(FnType::new(
            context,
            &signature.argument_types(context),
            signature.ret.ty,
        ));
    if is_private {
        let private_sym = context.intern("private");
        func_builder = func_builder.meta(
            "sym_visibility",
            context.expr(ExprView::String(private_sym)),
        );
    }
    if signature.ret.indirect {
        func_builder = func_builder.meta("result_address", context.expr(ExprView::Bool(true)));
    }
    let argument_alignments = signature.argument_alignments();
    if argument_alignments.iter().any(|&alignment| alignment > 1) {
        let vals: Box<[ExprId]> = argument_alignments
            .iter()
            .map(|&a| context.expr(ExprView::Int(a as i64)))
            .collect();
        func_builder = func_builder.meta("argument_alignments", context.expr(ExprView::List(vals)));
    }
    let noalias = signature.noalias_arguments();
    if !noalias.is_empty() {
        let vals: Box<[ExprId]> = noalias
            .iter()
            .map(|&i| context.expr(ExprView::Int(i as i64)))
            .collect();
        func_builder = func_builder.meta("noalias", context.expr(ExprView::List(vals)));
    }
    let func_op = func_builder.build(insertion);
    (func_op, region.id(), param_ids)
}

#[expect(
    clippy::too_many_arguments,
    reason = "The explicit destination joins the existing frontend inputs."
)]
fn lower_function(
    context: &Context,
    typed: &TypedAst,
    func: NodeId,
    func_op: &func_ops::FuncOp,
    region: tir::RegionId,
    param_ids: &[ValueId],
    signatures: &HashMap<EntityId, Signature>,
    globals: &HashMap<EntityId, Global>,
    strings: &BTreeMap<String, String>,
    symbols: &mut Symbols,
) -> Result<(), Diagnostic> {
    let ast = typed.ast();
    let AstLeaf::Function { name, .. } = ast.get_leaf_data(func).unwrap() else {
        unreachable!("function node carries a function payload");
    };
    let signature = &signatures[&node_entity(typed, func)];
    let indirect_return = signature.ret.indirect.then(|| param_ids[0]);
    let parameter_start = usize::from(signature.ret.indirect);

    let mut cg = FnCodegen {
        context,
        symbols,
        typed,
        ast,
        builder: func_op.body(),
        locals: HashMap::new(),
        globals,
        strings,
        signatures,
        return_abi: &signature.ret,
        indirect_return,
        is_main: name == "main",
        terminated: false,
        return_slot: None,
        result_type: None,
        region,
        exit_block: None,
        label_blocks: HashMap::new(),
        structured_loops: false,
        break_targets: Vec::new(),
        continue_targets: Vec::new(),
        values: HashMap::new(),
    };
    cg.lower_body(func, &param_ids[parameter_start..], &signature.params)?;

    Ok(())
}
