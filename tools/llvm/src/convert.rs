//! Lower the [`ast`] into TIR, targeting the `builtin` and `ptr` dialects.
//! Instructions the parser flagged as [`ast::Inst::Unsupported`] — and any
//! construct with no TIR equivalent today — produce an error rather than a
//! silent drop.

use tir::BlockHandle;

type HashMap<K, V> = std::collections::HashMap<K, V, tir_adt::FxBuildHasher>;

use tir::builtin::{
    self, FloatType, FnType, IntegerType, Predicate, UnitType, VarArgsType, ops as bops,
};
use tir::cfg::{ops as cbops, target_expr};
use tir::fp::{self, BinaryOp};
use tir::func::ops as func_ops;
use tir::ptr::{PtrType, ops as pops};
use tir::{Context, ExprId, ExprView, InsertionPoint, RegionHandle, TypeId, ValueId};

use crate::ast::{self, BinOp, CastOp, Inst, Type};
use crate::error::Error;

/// Lower an LLVM module using the selected target's data layout when supplied.
/// Without a target layout, pointers retain the importer's 64-bit default.
pub fn import(
    context: &Context,
    module: &ast::Module,
    data_layout: Option<ExprId>,
    target_env: Option<ExprId>,
) -> Result<builtin::ModuleOp, Error> {
    let mod_region = RegionHandle::create(context);
    let mod_entry = BlockHandle::create(context, vec![]);
    mod_region.add_block(mod_entry.id());
    let mut m = bops::ModuleOpBuilder::new(context).region(mod_region.id());
    if let Some(spec) = data_layout {
        m = m.meta(tir::LAYOUT_SPEC, spec);
    }
    if let Some(env) = target_env {
        m = m.meta(tir::TARGET_ENV, env);
    }
    let m = m.build(InsertionPoint::Root);
    let builder = m.body();
    let mut callees = Callees::new(builder.clone());
    let layout = Layout {
        named: module.named_types.iter().cloned().collect(),
        pointer_width: data_layout
            .and_then(|layout| tir::DataLayout::from_expr(context, layout))
            .and_then(|layout| layout.pointer_size())
            .unwrap_or(64),
    };
    let globals = lower_globals(context, module, &builder, &layout)?;
    let mut function_types: HashMap<_, _> = module
        .functions
        .iter()
        .map(|function| {
            (
                function.name.clone(),
                (
                    function
                        .params
                        .iter()
                        .map(|param| param.ty.clone())
                        .collect(),
                    function.ret.clone(),
                    false,
                ),
            )
        })
        .collect();
    function_types.extend(module.declarations.iter().map(|declaration| {
        (
            declaration.name.clone(),
            (
                declaration.params.clone(),
                declaration.ret.clone(),
                declaration.variadic,
            ),
        )
    }));
    let mut prepared = Vec::with_capacity(module.functions.len());
    for func in &module.functions {
        let region = tir::RegionHandle::create(context);
        let ret_ty = lower_type(context, &func.ret)?;
        let mut parameters = Vec::with_capacity(func.params.len());
        let mut entry_args = Vec::with_capacity(func.params.len());
        for param in &func.params {
            let ty = lower_type(context, &param.ty)?;
            parameters.push(ty);
            entry_args.push(context.builder().create_value(ty, None));
        }
        let defined_args = func
            .params
            .iter()
            .enumerate()
            .filter_map(|(index, param)| param.noundef.then_some(index))
            .collect::<Vec<_>>();
        let mut op = func_ops::FuncOpBuilder::new(context)
            .str(func.name.as_str())
            .ty(ret_ty)
            .region(region.id())
            .result_type(FnType::new(context, &parameters, ret_ty));
        if !defined_args.is_empty() {
            let vals: Box<[ExprId]> = defined_args
                .iter()
                .map(|&i| context.expr(ExprView::Int(i as i64)))
                .collect();
            op = op.meta("defined_args", context.expr(ExprView::List(vals)));
        }
        if let Some(signed) = func.signed_return_extension {
            op = op.meta("return_extend_signed", context.expr(ExprView::Bool(signed)));
        }
        let op = op.build(builder.end());
        callees.define(&func.name, op.fn_value());
        prepared.push((func, region, entry_args));
    }
    for (func, region, entry_args) in prepared {
        lower_function(
            context,
            func,
            region,
            entry_args,
            &mut callees,
            &globals,
            &layout,
            &function_types,
        )?;
    }
    bops::module_end(context).build(builder.end());
    Ok(m)
}

/// The λ values calls name. Definitions are pre-registered before function
/// bodies lower; external declarations are emitted at the end of the module on
/// first call.
struct Callees {
    module_body: BlockHandle,
    by_name: HashMap<String, ValueId>,
}

impl Callees {
    fn new(module_body: BlockHandle) -> Self {
        Self {
            module_body,
            by_name: HashMap::default(),
        }
    }

    fn define(&mut self, name: &str, value: ValueId) {
        self.by_name.insert(name.to_string(), value);
    }

    fn value(&mut self, context: &Context, name: &str, args: &[TypeId], ret: TypeId) -> ValueId {
        if let Some(&value) = self.by_name.get(name) {
            return value;
        }
        let declaration = tir::func::declare_op(context, name, ret, args, self.module_body.end());
        let value = declaration.fn_value();
        self.by_name.insert(name.to_string(), value);
        value
    }
}

fn lower_type(context: &Context, ty: &Type) -> Result<TypeId, Error> {
    Ok(match ty {
        Type::Int(width) => IntegerType::new(context, u64::from(*width)),
        Type::Void => UnitType::new(context),
        Type::Ptr(None) => PtrType::opaque(context),
        Type::Ptr(Some(pointee)) => PtrType::typed(context, lower_type(context, pointee)?),
        Type::Float(16) => FloatType::f16(context),
        Type::Float(32) => FloatType::f32(context),
        Type::Float(64) => FloatType::f64(context),
        Type::Float(width) => {
            return Err(Error::Unsupported(format!("LLVM float width {width}")));
        }
        Type::Array(_, _) => return Err(Error::Unsupported("LLVM array value".into())),
        Type::Named(name) => {
            return Err(Error::Unsupported(format!(
                "LLVM named aggregate value %{name}"
            )));
        }
        Type::Struct(_) => return Err(Error::Unsupported("LLVM struct value".into())),
    })
}

fn lower_globals(
    context: &Context,
    module: &ast::Module,
    body: &BlockHandle,
    layout: &Layout,
) -> Result<HashMap<String, ValueId>, Error> {
    let mut values = HashMap::default();
    for global in &module.globals {
        let size = type_size(&global.ty, layout)?;
        let mut builder = match &global.initializer {
            ast::GlobalInitializer::External => bops::global_external(context, &global.name),
            ast::GlobalInitializer::Zero | ast::GlobalInitializer::Null => {
                bops::global_zero(context, &global.name, size, global.align)
            }
            ast::GlobalInitializer::Integer(value) => {
                let mut bytes = vec![0; size as usize];
                let raw = value.to_le_bytes();
                let copied = bytes.len().min(raw.len());
                bytes[..copied].copy_from_slice(&raw[..copied]);
                bops::global_bytes(context, &global.name, bytes, global.align)
            }
            ast::GlobalInitializer::CString(bytes) | ast::GlobalInitializer::Bytes(bytes) => {
                validate_initializer_size(&global.name, size, bytes.len())?;
                bops::global_bytes(context, &global.name, bytes.clone(), global.align)
            }
            ast::GlobalInitializer::Symbols(symbols) => {
                let pointer_bytes = u64::from(layout.pointer_width / 8);
                let bytes = vec![0; size as usize];
                let reloc_ctor = context.intern("builtin.reloc");
                let relocations: Box<[ExprId]> = symbols
                    .iter()
                    .enumerate()
                    .map(|(index, symbol)| {
                        let sym = context.intern(symbol);
                        context.expr(ExprView::Term {
                            name: reloc_ctor,
                            args: Box::new([
                                context.expr(ExprView::Int((index as u64 * pointer_bytes) as i64)),
                                context.expr(ExprView::String(sym)),
                                context.expr(ExprView::Int(0)),
                                context.expr(ExprView::Int(pointer_bytes as i64)),
                            ]),
                        })
                    })
                    .collect();
                bops::global_bytes(context, &global.name, bytes, global.align)
                    .meta("relocations", context.expr(ExprView::List(relocations)))
            }
            ast::GlobalInitializer::SymbolDifferences(differences) => {
                let diff_ctor = context.intern("builtin.sym_diff");
                let entries: Box<[ExprId]> = differences
                    .iter()
                    .enumerate()
                    .map(|(index, difference)| {
                        let sym = context.intern(&difference.symbol);
                        let base = context.intern(&difference.base);
                        context.expr(ExprView::Term {
                            name: diff_ctor,
                            args: Box::new([
                                context.expr(ExprView::Int((index as u64 * 4) as i64)),
                                context.expr(ExprView::String(sym)),
                                context.expr(ExprView::String(base)),
                                context.expr(ExprView::Int(4)),
                            ]),
                        })
                    })
                    .collect();
                bops::global_bytes(context, &global.name, vec![0; size as usize], global.align)
                    .meta("symbol_differences", context.expr(ExprView::List(entries)))
            }
        };
        if global.private {
            let sym = context.intern("private");
            builder = builder.meta("sym_visibility", context.expr(ExprView::String(sym)));
        }
        if global.constant {
            let sym = context.intern(".rodata");
            builder = builder.meta("section", context.expr(ExprView::String(sym)));
        }
        let op = builder.build(body.end());
        values.insert(global.name.clone(), op.address());
    }
    Ok(values)
}

fn validate_initializer_size(name: &str, expected: u64, actual: usize) -> Result<(), Error> {
    if u64::try_from(actual) != Ok(expected) {
        return Err(Error::Parse(format!(
            "global @{name} initializer has {actual} bytes, expected {expected}"
        )));
    }
    Ok(())
}

struct Layout {
    named: HashMap<String, Type>,
    pointer_width: u32,
}

fn type_size(ty: &Type, layout: &Layout) -> Result<u64, Error> {
    Ok(match ty {
        Type::Int(width) | Type::Float(width) => u64::from(width.div_ceil(8)),
        Type::Ptr(_) => u64::from(layout.pointer_width / 8),
        Type::Array(count, elem) => count * type_size(elem, layout)?,
        Type::Named(name) => type_size(
            layout
                .named
                .get(name)
                .ok_or_else(|| Error::Parse(format!("undefined type %{name}")))?,
            layout,
        )?,
        Type::Struct(fields) => struct_layout(fields, layout)?.0,
        Type::Void => 0,
    })
}

fn type_align(ty: &Type, layout: &Layout) -> Result<u64, Error> {
    Ok(match ty {
        Type::Array(_, elem) => type_align(elem, layout)?,
        Type::Named(name) => type_align(
            layout
                .named
                .get(name)
                .ok_or_else(|| Error::Parse(format!("undefined type %{name}")))?,
            layout,
        )?,
        Type::Struct(fields) => struct_layout(fields, layout)?.1,
        _ => type_size(ty, layout)?.clamp(1, 8),
    })
}

fn struct_layout(fields: &[Type], layout: &Layout) -> Result<(u64, u64), Error> {
    let mut size: u64 = 0;
    let mut max_align = 1;
    for field in fields {
        let align = type_align(field, layout)?;
        size = size.div_ceil(align) * align;
        size += type_size(field, layout)?;
        max_align = max_align.max(align);
    }
    Ok((size.div_ceil(max_align) * max_align, max_align))
}

#[allow(clippy::too_many_arguments)]
fn lower_function(
    context: &Context,
    func: &ast::Function,
    region: tir::RegionHandle,
    mut entry_args: Vec<tir::Value>,
    callees: &mut Callees,
    globals: &HashMap<String, ValueId>,
    layout: &Layout,
    function_types: &HashMap<String, (Vec<Type>, Type, bool)>,
) -> Result<(), Error> {
    let mut values: HashMap<String, ValueId> = HashMap::default();
    for (param, value) in func.params.iter().zip(&entry_args) {
        values.insert(param.name.clone(), value.id());
    }

    // Pre-create every block and phi result so branches and phis can resolve
    // targets and phi values without back-patching.
    let mut blocks: Vec<BlockHandle> = Vec::new();
    let mut by_label: HashMap<String, BlockHandle> = HashMap::default();
    for (i, block) in func.blocks.iter().enumerate() {
        let mut args = if i == 0 {
            std::mem::take(&mut entry_args)
        } else {
            Vec::new()
        };
        for inst in &block.insts {
            if let Inst::Phi { result, ty, .. } = inst {
                let value = context
                    .builder()
                    .create_value(lower_type(context, ty)?, None);
                values.insert(result.clone(), value.id());
                args.push(value);
            }
        }
        let created = tir::BlockHandle::create(context, args);
        region.add_block(created.id());
        if let Some(label) = &block.label {
            by_label.insert(label.clone(), created.clone());
        }
        blocks.push(created);
    }

    let phis: HashMap<_, _> = func
        .blocks
        .iter()
        .filter_map(|block| {
            block
                .label
                .as_ref()
                .map(|label| (label.clone(), &block.insts))
        })
        .collect();
    let definitions: HashMap<_, _> = func
        .blocks
        .iter()
        .flat_map(|block| &block.insts)
        .filter_map(|inst| inst_result_name(inst).map(|name| (name, inst)))
        .collect();
    let implicit_entry_label = func
        .params
        .iter()
        .filter_map(|param| param.name.parse::<u64>().ok())
        .max()
        .map_or(0, |value| value + 1)
        .to_string();
    let mut gep_displacements: HashMap<ValueId, (ValueId, i64)> = HashMap::default();
    // Visit blocks in RPO so dominating definitions populate `values` before
    // any dominated use or predecessor phi edge reads them.
    for index in rpo_order(&func.blocks) {
        let block = &func.blocks[index];
        let builder = blocks[index].clone();
        let current_label = block.label.clone().unwrap_or_else(|| {
            if index == 0 {
                implicit_entry_label.clone()
            } else {
                index.to_string()
            }
        });
        for inst in &block.insts {
            lower_inst(
                context,
                inst,
                &builder,
                &mut values,
                &by_label,
                callees,
                globals,
                layout,
                function_types,
                &current_label,
                &phis,
                &definitions,
                &mut gep_displacements,
            )?;
        }
    }

    Ok(())
}

fn rpo_order(blocks: &[ast::Block]) -> Vec<usize> {
    if blocks.is_empty() {
        return Vec::new();
    }
    let label_to_index: HashMap<&str, usize> = blocks
        .iter()
        .enumerate()
        .filter_map(|(i, b)| b.label.as_deref().map(|label| (label, i)))
        .collect();
    let mut visited = vec![false; blocks.len()];
    let mut postorder = Vec::with_capacity(blocks.len());
    let mut stack: Vec<(usize, bool)> = vec![(0, false)];
    while let Some((idx, expanded)) = stack.pop() {
        if expanded {
            postorder.push(idx);
            continue;
        }
        if visited[idx] {
            continue;
        }
        visited[idx] = true;
        stack.push((idx, true));
        if let Some(term) = blocks[idx].insts.last() {
            let mut push = |label: &str| {
                if let Some(&target) = label_to_index.get(label)
                    && !visited[target]
                {
                    stack.push((target, false));
                }
            };
            match term {
                Inst::Br { dest } => push(dest),
                Inst::CondBr {
                    if_true, if_false, ..
                } => {
                    push(if_false);
                    push(if_true);
                }
                Inst::Switch { default, cases, .. } => {
                    for (_, target) in cases.iter().rev() {
                        push(target);
                    }
                    push(default);
                }
                _ => {}
            }
        }
    }
    postorder.reverse();
    for (idx, seen) in visited.into_iter().enumerate() {
        if !seen {
            postorder.push(idx);
        }
    }
    postorder
}

fn inst_result_name(inst: &Inst) -> Option<&str> {
    match inst {
        Inst::Binary { result, .. }
        | Inst::FNeg { result, .. }
        | Inst::ICmp { result, .. }
        | Inst::FCmp { result, .. }
        | Inst::Cast { result, .. }
        | Inst::Alloca { result, .. }
        | Inst::Load { result, .. }
        | Inst::GetElementPtr { result, .. }
        | Inst::Phi { result, .. }
        | Inst::Select { result, .. } => Some(result),
        Inst::Call { result, .. } => result.as_deref(),
        _ => None,
    }
}

fn widening_no_wrap<'a>(
    cast: &Inst,
    definitions: &HashMap<&str, &'a Inst>,
    values: &HashMap<String, ValueId>,
) -> Option<(BinOp, &'a ast::Operand, &'a ast::Operand)> {
    let Inst::Cast {
        op: CastOp::SExt,
        from: Type::Int(source_width),
        to: Type::Int(destination_width),
        value: ast::Operand::Ref(name),
        ..
    } = cast
    else {
        return None;
    };
    if source_width >= destination_width {
        return None;
    }
    let Inst::Binary {
        op: op @ (BinOp::Add | BinOp::Sub),
        no_signed_wrap: true,
        ty: Type::Int(width),
        lhs,
        rhs,
        ..
    } = *definitions.get(name.as_str())?
    else {
        return None;
    };
    if width != source_width {
        return None;
    }
    let variable = match (lhs, rhs) {
        (ast::Operand::Ref(name), ast::Operand::ConstInt(_))
        | (ast::Operand::ConstInt(_), ast::Operand::Ref(name)) => name,
        _ => return None,
    };
    values.contains_key(variable).then_some((*op, lhs, rhs))
}

fn affine_no_wrap_index<'a>(
    index_type: &Type,
    index: &ast::Operand,
    definitions: &HashMap<&str, &'a Inst>,
    values: &HashMap<String, ValueId>,
) -> Option<(&'a Type, &'a ast::Operand, i64)> {
    let (Type::Int(64), ast::Operand::Ref(name)) = (index_type, index) else {
        return None;
    };
    let cast = *definitions.get(name.as_str())?;
    let Inst::Cast {
        from: source @ Type::Int(width),
        to,
        ..
    } = cast
    else {
        return None;
    };
    if to != index_type || *width == 0 || *width >= 64 {
        return None;
    }
    let (BinOp::Add, lhs, rhs) = widening_no_wrap(cast, definitions, values)? else {
        return None;
    };
    let (variable, constant) = match (lhs, rhs) {
        (variable @ ast::Operand::Ref(_), ast::Operand::ConstInt(constant))
        | (ast::Operand::ConstInt(constant), variable @ ast::Operand::Ref(_)) => {
            (variable, constant)
        }
        _ => return None,
    };
    Some((source, variable, gep_index(*constant, *width)))
}

fn lower_fneg(
    context: &Context,
    body: &BlockHandle,
    ty: &Type,
    input: ValueId,
) -> Result<ValueId, Error> {
    let Type::Float(width) = *ty else {
        return Err(Error::Unsupported(format!("fneg on non-float type {ty:?}")));
    };
    let bits_ty = IntegerType::new(context, u64::from(width));
    let bits = bops::bitcast(context)
        .val(input)
        .result_type(bits_ty)
        .build(body.end())
        .result();
    let sign = constant(context, body, 1_i64 << (width - 1), bits_ty);
    let negated = bops::xori(context)
        .val(bits)
        .val(sign)
        .result_type(bits_ty)
        .build(body.end())
        .result();
    Ok(bops::bitcast(context)
        .val(negated)
        .result_type(lower_type(context, ty)?)
        .build(body.end())
        .result())
}

fn lower_fcmp(
    context: &Context,
    body: &BlockHandle,
    pred: &str,
    lhs: ValueId,
    rhs: ValueId,
) -> Result<ValueId, Error> {
    let predicate = parse_predicate(
        if pred == "ult" { "oge" } else { pred },
        Predicate::FLOAT,
        "fcmp",
    )?;
    let comparison = fp::CmpOpBuilder::new(context)
        .val(lhs)
        .val(rhs)
        .operand(predicate.to_expr(context, "fp.pred"))
        .result_type(IntegerType::new(context, 1))
        .build(body.end())
        .result();
    if pred == "ult" {
        Ok(bops::xori(context)
            .val(comparison)
            .val(constant(context, body, 1, IntegerType::new(context, 1)))
            .result_type(IntegerType::new(context, 1))
            .build(body.end())
            .result())
    } else {
        Ok(comparison)
    }
}

#[allow(clippy::cognitive_complexity, clippy::too_many_arguments)]
fn lower_inst(
    context: &Context,
    inst: &Inst,
    body: &BlockHandle,
    values: &mut HashMap<String, ValueId>,
    by_label: &HashMap<String, BlockHandle>,
    callees: &mut Callees,
    globals: &HashMap<String, ValueId>,
    layout: &Layout,
    function_types: &HashMap<String, (Vec<Type>, Type, bool)>,
    current_label: &str,
    phis: &HashMap<String, &Vec<Inst>>,
    definitions: &HashMap<&str, &Inst>,
    gep_displacements: &mut HashMap<ValueId, (ValueId, i64)>,
) -> Result<(), Error> {
    // Resolve an operand to a value, materialising a `builtin.constant` for
    // inline integer literals (TIR has no inline constants).
    macro_rules! val {
        ($op:expr, $ty:expr) => {
            match $op {
                ast::Operand::Ref(name) => *values
                    .get(name)
                    .ok_or_else(|| Error::UndefinedValue(name.clone()))?,
                ast::Operand::ConstInt(value) => integer_operand(context, body, *value, $ty)?,
                ast::Operand::ConstFloat(value) => float_constant(context, body, *value, $ty)?,
                ast::Operand::Global(name) => match globals.get(name) {
                    Some(value) => *value,
                    None => {
                        let (params, ret, variadic) = function_types
                            .get(name)
                            .ok_or_else(|| Error::UndefinedValue(format!("@{name}")))?;
                        let mut params = params
                            .iter()
                            .map(|ty| lower_type(context, ty))
                            .collect::<Result<Vec<_>, _>>()?;
                        if *variadic {
                            params.push(VarArgsType::new(context));
                        }
                        let ret = lower_type(context, ret)?;
                        let function = callees.value(context, name, &params, ret);
                        bops::fn_to_ptr(context)
                            .val(function)
                            .result_type(PtrType::opaque(context))
                            .build(body.end())
                            .result()
                    }
                },
                ast::Operand::Null => pops::null(context)
                    .result_type(PtrType::opaque(context))
                    .build(body.end())
                    .result(),
                ast::Operand::Undef => match $ty {
                    Type::Ptr(_) => pops::null(context)
                        .result_type(PtrType::opaque(context))
                        .build(body.end())
                        .result(),
                    Type::Float(width) => float_bits(context, body, 0, *width, $ty)?,
                    _ => constant(context, body, 0, lower_type(context, $ty)?),
                },
                ast::Operand::GetElementPtr {
                    source,
                    base,
                    indices,
                } => {
                    let base = match base.as_ref() {
                        ast::Operand::Ref(name) => *values
                            .get(name)
                            .ok_or_else(|| Error::UndefinedValue(name.clone()))?,
                        ast::Operand::Global(name) => *globals
                            .get(name)
                            .ok_or_else(|| Error::UndefinedValue(format!("@{name}")))?,
                        _ => return Err(Error::Unsupported("nested getelementptr base".into())),
                    };
                    lower_gep(
                        context,
                        body,
                        base,
                        source,
                        indices,
                        values,
                        layout,
                        definitions,
                        gep_displacements,
                    )?
                }
            }
        };
    }
    match inst {
        Inst::Binary {
            result,
            op,
            ty,
            lhs,
            rhs,
            ..
        } => {
            let t = lower_type(context, ty)?;
            let l = val!(lhs, ty);
            let r = val!(rhs, ty);
            let id = lower_binary(context, body, *op, l, r, t)?;
            values.insert(result.clone(), id);
        }
        Inst::FNeg { result, ty, value } => {
            let input = val!(value, ty);
            let id = lower_fneg(context, body, ty, input)?;
            values.insert(result.clone(), id);
        }
        Inst::ICmp {
            result,
            pred,
            ty,
            lhs,
            rhs,
        } => {
            let l = val!(lhs, ty);
            let r = val!(rhs, ty);
            let id = lower_icmp(context, body, pred, ty, l, r)?;
            values.insert(result.clone(), id);
        }
        Inst::FCmp {
            result,
            pred,
            ty,
            lhs,
            rhs,
        } => {
            let lhs = val!(lhs, ty);
            let rhs = val!(rhs, ty);
            let value = lower_fcmp(context, body, pred, lhs, rhs)?;
            values.insert(result.clone(), value);
        }
        Inst::Cast {
            result,
            op,
            non_negative,
            from,
            value,
            to,
        } => {
            let destination = lower_type(context, to)?;
            let id = if let Some((binary, lhs, rhs)) = widening_no_wrap(inst, definitions, values) {
                // Lower literals at the source width first: a positive LLVM
                // spelling can denote a negative narrow bit pattern.
                let lhs = val!(lhs, from);
                let rhs = val!(rhs, from);
                let lhs = lower_cast(context, body, CastOp::SExt, false, lhs, destination, layout);
                let rhs = lower_cast(context, body, CastOp::SExt, false, rhs, destination, layout);
                lower_binary(context, body, binary, lhs, rhs, destination)?
            } else {
                let input = val!(value, from);
                lower_cast(
                    context,
                    body,
                    *op,
                    *non_negative,
                    input,
                    destination,
                    layout,
                )
            };
            values.insert(result.clone(), id);
        }
        Inst::Alloca { result, ty, align } => {
            let bytes = type_size(ty, layout)?;
            let align = align.unwrap_or(type_align(ty, layout)?);
            let o = pops::alloca(context)
                .int(bytes as i64)
                .int(align as i64)
                .result_type(PtrType::opaque(context))
                .build(body.end());
            values.insert(result.clone(), o.result());
        }
        Inst::Load { result, ty, ptr } => {
            let p = val!(ptr, &Type::Ptr(None));
            let o = pops::load(context)
                .val(p)
                .bool(false)
                .result_type(lower_type(context, ty)?)
                .build(body.end());
            values.insert(result.clone(), o.result());
        }
        Inst::Store { ty, value, ptr } => {
            let v = val!(value, ty);
            let p = val!(ptr, &Type::Ptr(None));
            pops::store(context)
                .val(v)
                .val(p)
                .bool(false)
                .build(body.end());
        }
        Inst::GetElementPtr {
            result,
            source,
            base,
            indices,
        } => {
            let base = val!(base, &Type::Ptr(None));
            let address = lower_gep(
                context,
                body,
                base,
                source,
                indices,
                values,
                layout,
                definitions,
                gep_displacements,
            )?;
            values.insert(result.clone(), address);
        }
        Inst::Phi { .. } => {}
        Inst::Select {
            result,
            cond,
            ty,
            if_true,
            if_false,
        } => {
            let cond = val!(cond, &Type::Int(1));
            let selected_value = if matches!(
                (ty, if_true, if_false),
                (
                    Type::Int(_),
                    ast::Operand::ConstInt(1),
                    ast::Operand::ConstInt(0)
                )
            ) {
                resize_unsigned(context, body, cond, lower_type(context, ty)?)
            } else {
                let selected = val!(if_true, ty);
                let alternative = val!(if_false, ty);
                lower_select(context, body, cond, selected, alternative, ty, layout)?
            };
            values.insert(result.clone(), selected_value);
        }
        Inst::Br { dest } => {
            lower_br(
                context,
                body,
                dest,
                current_label,
                phis,
                values,
                globals,
                by_label,
            )?;
        }
        Inst::CondBr {
            cond,
            if_true,
            if_false,
        } => {
            let c = val!(cond, &Type::Int(1));
            lower_cond_br(
                context,
                body,
                c,
                if_true,
                if_false,
                current_label,
                phis,
                values,
                globals,
                by_label,
            )?;
        }
        Inst::Switch {
            ty,
            value,
            default,
            cases,
        } => {
            let selector = val!(value, ty);
            lower_switch(
                context,
                body,
                selector,
                ty,
                default,
                cases,
                current_label,
                phis,
                values,
                globals,
                by_label,
            )?;
        }
        Inst::Ret { value } => match value {
            None => {
                func_ops::r#return(context)
                    .option(None)
                    .list([])
                    .build(body.end());
            }
            Some((ty, op)) => {
                let v = val!(op, ty);
                let v_expr = context.expr(ExprView::Val(v));
                func_ops::r#return(context)
                    .option(Some(v_expr))
                    .list([])
                    .build(body.end());
            }
        },
        Inst::Call {
            result,
            ret,
            callee,
            args,
        } => {
            let mut arg_ids = Vec::with_capacity(args.len());
            for arg in args {
                arg_ids.push(val!(&arg.value, &arg.ty));
            }
            let ret_ty = lower_type(context, ret)?;
            match callee {
                ast::Operand::Global(name) if name.starts_with("llvm.") => {
                    let value =
                        lower_intrinsic(context, body, name, &arg_ids, ret, ret_ty, layout)?;
                    if let (Some(result), Some(value)) = (result, value) {
                        values.insert(result.clone(), value);
                    }
                    return Ok(());
                }
                _ => {}
            }
            let callee = match callee {
                ast::Operand::Global(name) => {
                    let declared = function_types.get(name);
                    let mut params = match declared {
                        Some((params, _, _)) => params
                            .iter()
                            .map(|ty| lower_type(context, ty))
                            .collect::<Result<Vec<_>, _>>()?,
                        None => {
                            let view = context.view();
                            arg_ids.iter().map(|&arg| view.value_type(arg)).collect()
                        }
                    };
                    if declared.is_some_and(|(_, _, variadic)| *variadic) {
                        params.push(VarArgsType::new(context));
                    }
                    callees.value(context, name.as_str(), &params, ret_ty)
                }
                ast::Operand::Ref(name) => {
                    let view = context.view();
                    let arg_types: Vec<_> =
                        arg_ids.iter().map(|&arg| view.value_type(arg)).collect();
                    let signature = FnType::new(context, &arg_types, ret_ty);
                    let address = *values
                        .get(name)
                        .ok_or_else(|| Error::UndefinedValue(name.clone()))?;
                    bops::ptr_to_fn(context)
                        .val(address)
                        .result_type(signature)
                        .build(body.end())
                        .result()
                }
                _ => return Err(Error::Unsupported("invalid call target".into())),
            };
            let mut call = func_ops::CallOpBuilder::new(context).val(callee);
            for arg in arg_ids {
                call = call.val(arg);
            }
            call = call.list([]).result_type(ret_ty);
            if args.iter().any(|arg| arg.signed_extension.is_some()) {
                let extensions: Box<[ExprId]> = args
                    .iter()
                    .map(|arg| {
                        context.expr(ExprView::Int(match arg.signed_extension {
                            Some(true) => 1,
                            Some(false) => 2,
                            None => 0,
                        }))
                    })
                    .collect();
                call = call.meta(
                    "abi_argument_extensions",
                    context.expr(ExprView::List(extensions)),
                );
            }
            let o = call.build(body.end());
            if let Some(name) = result {
                values.insert(name.clone(), o.result());
            }
        }
        Inst::Unsupported(opcode) => return Err(Error::Unsupported(opcode.clone())),
    }
    Ok(())
}
fn lower_binary(
    context: &Context,
    body: &BlockHandle,
    kind: BinOp,
    lhs: ValueId,
    rhs: ValueId,
    ty: TypeId,
) -> Result<ValueId, Error> {
    macro_rules! integer {
        ($builder:path) => {{
            Ok($builder(context)
                .val(lhs)
                .val(rhs)
                .result_type(ty)
                .build(body.end())
                .result())
        }};
    }
    let fp = match kind {
        BinOp::Add => {
            return Ok(bops::addi(context)
                .val(lhs)
                .val(rhs)
                .option(None)
                .option(None)
                .result_type(ty)
                .build(body.end())
                .result());
        }
        BinOp::Sub => {
            return Ok(bops::subi(context)
                .val(lhs)
                .val(rhs)
                .option(None)
                .option(None)
                .result_type(ty)
                .build(body.end())
                .result());
        }
        BinOp::Mul => return integer!(bops::muli),
        BinOp::And => return integer!(bops::andi),
        BinOp::Or => return integer!(bops::ori),
        BinOp::Xor => return integer!(bops::xori),
        BinOp::Shl => return integer!(bops::shli),
        BinOp::LShr => return integer!(bops::shrui),
        BinOp::AShr => return integer!(bops::shrsi),
        BinOp::SDiv => return integer!(bops::divsi),
        BinOp::UDiv => return integer!(bops::divui),
        BinOp::SRem => return integer!(bops::remsi),
        BinOp::URem => return integer!(bops::remui),
        BinOp::FAdd => BinaryOp::Add,
        BinOp::FSub => BinaryOp::Sub,
        BinOp::FMul => BinaryOp::Mul,
        BinOp::FDiv => BinaryOp::Div,
    };
    let view = context.view();
    if FloatType::view(context, ty).is_none()
        || view.value_type(lhs) != ty
        || view.value_type(rhs) != ty
    {
        return Err(Error::Parse(
            "floating arithmetic operands must match their declared float type".into(),
        ));
    }
    Ok(fp.materialize(context, body, lhs, rhs))
}

#[allow(clippy::too_many_arguments)]
fn resolve_branch_target(
    context: &Context,
    body: &BlockHandle,
    destination: &str,
    current_label: &str,
    phis: &HashMap<String, &Vec<Inst>>,
    values: &HashMap<String, ValueId>,
    globals: &HashMap<String, ValueId>,
    by_label: &HashMap<String, BlockHandle>,
) -> Result<ExprId, Error> {
    let target = by_label
        .get(destination)
        .ok_or_else(|| Error::UndefinedBlock(destination.into()))?
        .id();
    let args = phi_arguments(
        context,
        body,
        destination,
        current_label,
        phis,
        values,
        globals,
    )?;
    Ok(target_expr(context, target, &args))
}

#[allow(clippy::too_many_arguments)]
fn lower_br(
    context: &Context,
    body: &BlockHandle,
    destination: &str,
    current_label: &str,
    phis: &HashMap<String, &Vec<Inst>>,
    values: &HashMap<String, ValueId>,
    globals: &HashMap<String, ValueId>,
    by_label: &HashMap<String, BlockHandle>,
) -> Result<(), Error> {
    let target = resolve_branch_target(
        context,
        body,
        destination,
        current_label,
        phis,
        values,
        globals,
        by_label,
    )?;
    cbops::br(context).operand(target).build(body.end());
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn lower_cond_br(
    context: &Context,
    body: &BlockHandle,
    condition: ValueId,
    if_true: &str,
    if_false: &str,
    current_label: &str,
    phis: &HashMap<String, &Vec<Inst>>,
    values: &HashMap<String, ValueId>,
    globals: &HashMap<String, ValueId>,
    by_label: &HashMap<String, BlockHandle>,
) -> Result<(), Error> {
    let true_target = resolve_branch_target(
        context,
        body,
        if_true,
        current_label,
        phis,
        values,
        globals,
        by_label,
    )?;
    let false_target = resolve_branch_target(
        context,
        body,
        if_false,
        current_label,
        phis,
        values,
        globals,
        by_label,
    )?;
    cbops::cond_br(context)
        .val(condition)
        .operand(true_target)
        .operand(false_target)
        .build(body.end());
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn lower_switch(
    context: &Context,
    body: &BlockHandle,
    selector: ValueId,
    ty: &Type,
    default: &str,
    cases: &[(i64, String)],
    current_label: &str,
    phis: &HashMap<String, &Vec<Inst>>,
    values: &HashMap<String, ValueId>,
    globals: &HashMap<String, ValueId>,
    by_label: &HashMap<String, BlockHandle>,
) -> Result<(), Error> {
    let Type::Int(width) = ty else {
        return Err(Error::Parse(format!("switch on a non-integer type {ty:?}")));
    };
    let successor = |label: &str| -> Result<tir::cfg::Successor, Error> {
        let block = by_label
            .get(label)
            .ok_or_else(|| Error::UndefinedBlock(label.into()))?
            .id();
        let args = phi_arguments(context, body, label, current_label, phis, values, globals)?;
        Ok((block, args))
    };
    let cases = cases
        .iter()
        .map(|(case, label)| {
            Ok((
                tir::binding::truncate_bits(*case, *width),
                successor(label)?,
            ))
        })
        .collect::<Result<Vec<_>, Error>>()?;
    let (default_block, default_args) = successor(default)?;
    let case_vals: Vec<ExprId> = cases
        .iter()
        .map(|(v, _)| context.expr(ExprView::Int(*v as i64)))
        .collect();
    let case_targets: Vec<ExprId> = cases
        .iter()
        .map(|(_, (b, args))| target_expr(context, *b, args))
        .collect();
    tir::cfg::SwitchOpBuilder::new(context)
        .val(selector)
        .operand(target_expr(context, default_block, &default_args))
        .list(case_vals)
        .list(case_targets)
        .build(body.end());
    Ok(())
}

fn lower_intrinsic(
    context: &Context,
    body: &BlockHandle,
    name: &str,
    args: &[ValueId],
    ret: &Type,
    ret_ty: TypeId,
    layout: &Layout,
) -> Result<Option<ValueId>, Error> {
    if name.starts_with("llvm.lifetime.") || name == "llvm.assume" {
        return Ok(None);
    }
    if name.starts_with("llvm.memcpy.") {
        pops::memcpy(context)
            .val(args[0])
            .val(args[1])
            .val(args[2])
            .build(body.end());
        return Ok(None);
    }
    if name.starts_with("llvm.memset.") {
        pops::memset(context)
            .val(args[0])
            .val(args[1])
            .val(args[2])
            .build(body.end());
        return Ok(None);
    }
    if name.starts_with("llvm.umax.") {
        let cmp = lower_icmp(context, body, "uge", ret, args[0], args[1])?;
        return lower_select(context, body, cmp, args[0], args[1], ret, layout).map(Some);
    }
    if name.starts_with("llvm.smax.") {
        let cmp = lower_icmp(context, body, "sge", ret, args[0], args[1])?;
        return lower_select(context, body, cmp, args[0], args[1], ret, layout).map(Some);
    }
    if name == "llvm.load.relative.i64" {
        let offset_ty = IntegerType::new(context, u64::from(layout.pointer_width));
        let offset = resize_signed(context, body, args[1], offset_ty);
        let address = pops::ptradd(context)
            .val(args[0])
            .val(offset)
            .result_type(PtrType::opaque(context))
            .build(body.end())
            .result();
        let relative = pops::load(context)
            .val(address)
            .bool(false)
            .result_type(IntegerType::new(context, 32))
            .build(body.end())
            .result();
        let relative = resize_signed(context, body, relative, offset_ty);
        return Ok(Some(
            pops::ptradd(context)
                .val(args[0])
                .val(relative)
                .result_type(ret_ty)
                .build(body.end())
                .result(),
        ));
    }
    Err(Error::Unsupported(format!("intrinsic {name}")))
}

fn resize_unsigned(context: &Context, body: &BlockHandle, value: ValueId, ty: TypeId) -> ValueId {
    resize_integer(context, body, value, ty, false)
}

fn resize_signed(context: &Context, body: &BlockHandle, value: ValueId, ty: TypeId) -> ValueId {
    resize_integer(context, body, value, ty, true)
}

fn resize_integer(
    context: &Context,
    body: &BlockHandle,
    value: ValueId,
    ty: TypeId,
    signed: bool,
) -> ValueId {
    let width = |ty| IntegerType::view(context, ty).map(|integer| integer.width());
    match width(context.view().value_type(value)).cmp(&width(ty)) {
        std::cmp::Ordering::Less if signed => bops::extsi(context)
            .val(value)
            .result_type(ty)
            .build(body.end())
            .result(),
        std::cmp::Ordering::Less => bops::extui(context)
            .val(value)
            .result_type(ty)
            .build(body.end())
            .result(),
        std::cmp::Ordering::Greater => bops::trunci(context)
            .val(value)
            .result_type(ty)
            .build(body.end())
            .result(),
        std::cmp::Ordering::Equal => value,
    }
}

fn constant(context: &Context, body: &BlockHandle, value: i64, ty: TypeId) -> ValueId {
    bops::constant(context)
        .int(value)
        .result_type(ty)
        .build(body.end())
        .result()
}

fn integer_operand(
    context: &Context,
    body: &BlockHandle,
    value: i64,
    ty: &Type,
) -> Result<ValueId, Error> {
    match ty {
        Type::Float(32) => float_bits(context, body, i64::from((value as f32).to_bits()), 32, ty),
        Type::Float(_) => float_constant(context, body, value as f64, ty),
        _ => Ok(constant(context, body, value, lower_type(context, ty)?)),
    }
}

fn float_constant(
    context: &Context,
    body: &BlockHandle,
    value: f64,
    ty: &Type,
) -> Result<ValueId, Error> {
    let (bits, width) = match ty {
        Type::Float(32) => (i64::from((value as f32).to_bits()), 32),
        Type::Float(64) => (value.to_bits() as i64, 64),
        _ => {
            return Err(Error::Unsupported(
                "floating literal with non-floating type".into(),
            ));
        }
    };
    float_bits(context, body, bits, width, ty)
}

fn float_bits(
    context: &Context,
    body: &BlockHandle,
    bits: i64,
    width: u32,
    ty: &Type,
) -> Result<ValueId, Error> {
    let ty = lower_type(context, ty)?;
    let bits = constant(
        context,
        body,
        bits,
        IntegerType::new(context, u64::from(width)),
    );
    Ok(bops::bitcast(context)
        .val(bits)
        .result_type(ty)
        .build(body.end())
        .result())
}

fn lower_select(
    context: &Context,
    body: &BlockHandle,
    cond: ValueId,
    mut if_true: ValueId,
    mut if_false: ValueId,
    ty: &Type,
    layout: &Layout,
) -> Result<ValueId, Error> {
    let result_ty = lower_type(context, ty)?;
    let work_ty = match ty {
        Type::Ptr(_) => {
            let int_ty = IntegerType::new(context, u64::from(layout.pointer_width));
            let null = pops::null(context)
                .result_type(PtrType::opaque(context))
                .build(body.end());
            if_true = pops::ptrdiff(context)
                .val(if_true)
                .val(null.result())
                .result_type(int_ty)
                .build(body.end())
                .result();
            if_false = pops::ptrdiff(context)
                .val(if_false)
                .val(null.result())
                .result_type(int_ty)
                .build(body.end())
                .result();
            int_ty
        }
        Type::Float(width) => {
            let int_ty = IntegerType::new(context, u64::from(*width));
            if_true = bops::bitcast(context)
                .val(if_true)
                .result_type(int_ty)
                .build(body.end())
                .result();
            if_false = bops::bitcast(context)
                .val(if_false)
                .result_type(int_ty)
                .build(body.end())
                .result();
            int_ty
        }
        Type::Int(_) => result_ty,
        _ => return Err(Error::Unsupported("aggregate select".into())),
    };
    let mask = if context.view().value_type(cond) == work_ty {
        cond
    } else {
        bops::extsi(context)
            .val(cond)
            .result_type(work_ty)
            .build(body.end())
            .result()
    };
    let selected_true = bops::andi(context)
        .val(if_true)
        .val(mask)
        .result_type(work_ty)
        .build(body.end())
        .result();
    let inverted = bops::xori(context)
        .val(mask)
        .val(constant(context, body, -1, work_ty))
        .result_type(work_ty)
        .build(body.end())
        .result();
    let selected_false = bops::andi(context)
        .val(if_false)
        .val(inverted)
        .result_type(work_ty)
        .build(body.end())
        .result();
    let selected = bops::ori(context)
        .val(selected_true)
        .val(selected_false)
        .result_type(work_ty)
        .build(body.end())
        .result();
    Ok(match ty {
        Type::Ptr(_) => {
            let null = pops::null(context)
                .result_type(PtrType::opaque(context))
                .build(body.end());
            pops::ptradd(context)
                .val(null.result())
                .val(selected)
                .result_type(result_ty)
                .build(body.end())
                .result()
        }
        Type::Float(_) => bops::bitcast(context)
            .val(selected)
            .result_type(result_ty)
            .build(body.end())
            .result(),
        _ => selected,
    })
}

fn lower_icmp(
    context: &Context,
    body: &BlockHandle,
    predicate: &str,
    ty: &Type,
    lhs: ValueId,
    rhs: ValueId,
) -> Result<ValueId, Error> {
    let result_ty = IntegerType::new(context, 1);
    let predicate = parse_predicate(predicate, Predicate::INTEGER, "pointer icmp")?;
    Ok(if matches!(ty, Type::Ptr(_)) {
        tir::ptr::CmpOpBuilder::new(context)
            .val(lhs)
            .val(rhs)
            .operand(predicate.to_expr(context, "ptr.pred"))
            .result_type(result_ty)
            .build(body.end())
            .result()
    } else {
        bops::CmpIOpBuilder::new(context)
            .val(lhs)
            .val(rhs)
            .operand(predicate.to_expr(context, "builtin.int_pred"))
            .result_type(result_ty)
            .build(body.end())
            .result()
    })
}

fn lower_cast(
    context: &Context,
    body: &BlockHandle,
    cast: CastOp,
    non_negative: bool,
    input: ValueId,
    result_ty: TypeId,
    layout: &Layout,
) -> ValueId {
    match cast {
        CastOp::SExt => bops::extsi(context)
            .val(input)
            .result_type(result_ty)
            .build(body.end())
            .result(),
        CastOp::ZExt => bops::extui(context)
            .val(input)
            .result_type(result_ty)
            .build(body.end())
            .result(),
        CastOp::Trunc => bops::trunci(context)
            .val(input)
            .result_type(result_ty)
            .build(body.end())
            .result(),
        // Both casts zero-extend or truncate between the integer and the
        // pointer-sized address, which `ptr.ptrdiff` and `ptr.ptradd` take.
        CastOp::PtrToInt => {
            let null = pops::null(context)
                .result_type(PtrType::opaque(context))
                .build(body.end())
                .result();
            let address_ty = IntegerType::new(context, u64::from(layout.pointer_width));
            let address = pops::ptrdiff(context)
                .val(input)
                .val(null)
                .result_type(address_ty)
                .build(body.end())
                .result();
            resize_unsigned(context, body, address, result_ty)
        }
        CastOp::IntToPtr => {
            let address_ty = IntegerType::new(context, u64::from(layout.pointer_width));
            let address = resize_unsigned(context, body, input, address_ty);
            let null = pops::null(context)
                .result_type(PtrType::opaque(context))
                .build(body.end())
                .result();
            pops::ptradd(context)
                .val(null)
                .val(address)
                .result_type(result_ty)
                .build(body.end())
                .result()
        }
        CastOp::SIToFP | CastOp::UIToFP => {
            if cast == CastOp::SIToFP || non_negative {
                fp::from_si(context)
                    .val(input)
                    .result_type(result_ty)
                    .build(body.end())
                    .result()
            } else if layout.pointer_width == 64
                && IntegerType::view(context, context.view().value_type(input))
                    .is_some_and(|ty| ty.width() < 64)
            {
                let wide = bops::extui(context)
                    .val(input)
                    .result_type(IntegerType::new(context, 64))
                    .build(body.end())
                    .result();
                fp::from_si(context)
                    .val(wide)
                    .result_type(result_ty)
                    .build(body.end())
                    .result()
            } else {
                fp::from_ui(context)
                    .val(input)
                    .result_type(result_ty)
                    .build(body.end())
                    .result()
            }
        }
        CastOp::FPToSI => fp::to_si(context)
            .val(input)
            .result_type(result_ty)
            .build(body.end())
            .result(),
        CastOp::FPToUI
            if layout.pointer_width == 64
                && IntegerType::view(context, result_ty).is_some_and(|ty| ty.width() < 64) =>
        {
            // Every defined narrow unsigned result fits in the signed wide conversion.
            let wide = fp::to_si(context)
                .val(input)
                .result_type(IntegerType::new(context, 64))
                .build(body.end())
                .result();
            bops::trunci(context)
                .val(wide)
                .result_type(result_ty)
                .build(body.end())
                .result()
        }
        CastOp::FPToUI => fp::to_ui(context)
            .val(input)
            .result_type(result_ty)
            .build(body.end())
            .result(),
        CastOp::FPExt | CastOp::FPTrunc => fp::convert(context)
            .val(input)
            .result_type(result_ty)
            .build(body.end())
            .result(),
    }
}

fn phi_arguments(
    context: &Context,
    body: &BlockHandle,
    destination: &str,
    predecessor: &str,
    phis: &HashMap<String, &Vec<Inst>>,
    values: &HashMap<String, ValueId>,
    globals: &HashMap<String, ValueId>,
) -> Result<Vec<ValueId>, Error> {
    phis.get(destination)
        .into_iter()
        .flat_map(|insts| insts.iter().take_while(|inst| matches!(inst, Inst::Phi { .. })))
        .filter_map(|inst| match inst {
            Inst::Phi { ty, incoming, .. } => Some((ty, incoming)),
            _ => None,
        })
        .map(|(ty, incoming)| {
            let operand = incoming
                .iter()
                .find(|(_, block)| block == predecessor)
                .map(|(operand, _)| operand)
                .ok_or_else(|| {
                    Error::Parse(format!(
                        "phi in %{destination} has no incoming value from %{predecessor}"
                    ))
                })?;
            match operand {
                ast::Operand::Ref(name) => values
                    .get(name)
                    .copied()
                    .ok_or_else(|| Error::UndefinedValue(name.clone())),
                ast::Operand::ConstInt(value) => integer_operand(context, body, *value, ty),
                ast::Operand::ConstFloat(value) => float_constant(context, body, *value, ty),
                ast::Operand::Null => {
                    let op = pops::null(context)
                        .result_type(PtrType::opaque(context))
                        .build(body.end());
                    let result = op.result();
                    Ok(result)
                }
                ast::Operand::Global(name) => globals
                    .get(name)
                    .copied()
                    .ok_or_else(|| Error::UndefinedValue(format!("@{name}"))),
                _ => Err(Error::Unsupported("non-integer phi operand".into())),
            }
        })
        .collect()
}

#[allow(clippy::too_many_arguments)]
fn lower_gep(
    context: &Context,
    body: &BlockHandle,
    base: ValueId,
    source: &Type,
    indices: &[(Type, ast::Operand)],
    values: &HashMap<String, ValueId>,
    layout: &Layout,
    definitions: &HashMap<&str, &Inst>,
    gep_displacements: &mut HashMap<ValueId, (ValueId, i64)>,
) -> Result<ValueId, Error> {
    let offset_ty = IntegerType::new(context, u64::from(layout.pointer_width));
    let mut offset = None;
    let mut literal_offset = 0i64;
    let mut current = source.clone();
    for (position, (index_ty, index)) in indices.iter().enumerate() {
        let (scale, next, direct) = gep_step(&current, position, index, layout)?;
        let (index_ty, index) = if let Some((ty, variable, constant)) =
            affine_no_wrap_index(index_ty, index, definitions, values)
        {
            literal_offset = literal_offset.wrapping_add(constant.wrapping_mul(scale as i64));
            (ty, variable)
        } else {
            (index_ty, index)
        };
        if let ast::Operand::ConstInt(value) = index {
            let value = if direct {
                scale as i64
            } else {
                let Type::Int(width) = index_ty else {
                    return Err(Error::Unsupported("non-integer getelementptr index".into()));
                };
                gep_index(*value, *width).wrapping_mul(scale as i64)
            };
            literal_offset = literal_offset.wrapping_add(value);
            current = next;
            continue;
        }
        let index = match index {
            ast::Operand::Ref(name) => {
                let value = *values
                    .get(name)
                    .ok_or_else(|| Error::UndefinedValue(name.clone()))?;
                // An index is sign-extended or truncated to the pointer width.
                if !matches!(index_ty, Type::Int(_)) {
                    return Err(Error::Unsupported("non-integer getelementptr index".into()));
                }
                resize_signed(context, body, value, offset_ty)
            }
            _ => return Err(Error::Unsupported("non-integer getelementptr index".into())),
        };
        if scale == 0 {
            current = next;
            continue;
        }
        let term = if scale == 1 {
            index
        } else {
            let scale = constant(context, body, scale as i64, offset_ty);
            bops::muli(context)
                .val(index)
                .val(scale)
                .result_type(offset_ty)
                .build(body.end())
                .result()
        };
        offset = Some(match offset {
            Some(offset) => bops::addi(context)
                .val(offset)
                .val(term)
                .option(None)
                .option(None)
                .result_type(offset_ty)
                .build(body.end())
                .result(),
            None => term,
        });
        current = next;
    }
    let mut address = base;
    // A previously lowered GEP leaves its literal byte displacement outermost.
    // Combine that displacement here so the next dynamic index precedes it.
    if let Some(&(inner_base, prev_offset)) = gep_displacements.get(&base) {
        address = inner_base;
        literal_offset = literal_offset.wrapping_add(prev_offset);
    }
    if let Some(offset) = offset {
        address = pops::ptradd(context)
            .val(address)
            .val(offset)
            .result_type(PtrType::opaque(context))
            .build(body.end())
            .result();
    }
    if literal_offset != 0 {
        let base_before_lit = address;
        let literal = constant(context, body, literal_offset, offset_ty);
        address = pops::ptradd(context)
            .val(base_before_lit)
            .val(literal)
            .result_type(PtrType::opaque(context))
            .build(body.end())
            .result();
        gep_displacements.insert(address, (base_before_lit, literal_offset));
    }
    Ok(address)
}

fn gep_index(value: i64, width: u32) -> i64 {
    if width == 0 || width >= 64 {
        return value;
    }
    let shift = 64 - width;
    (value << shift) >> shift
}

fn gep_step(
    current: &Type,
    position: usize,
    index: &ast::Operand,
    layout: &Layout,
) -> Result<(u64, Type, bool), Error> {
    if position == 0 {
        return Ok((type_size(current, layout)?, current.clone(), false));
    }
    let current = match current {
        Type::Named(name) => layout
            .named
            .get(name)
            .ok_or_else(|| Error::Parse(format!("undefined type %{name}")))?,
        other => other,
    };
    match current {
        Type::Array(_, elem) => Ok((type_size(elem, layout)?, (**elem).clone(), false)),
        Type::Struct(fields) => {
            let ast::Operand::ConstInt(field) = index else {
                return Err(Error::Unsupported(
                    "dynamic struct getelementptr index".into(),
                ));
            };
            let field = usize::try_from(*field)
                .ok()
                .and_then(|field| fields.get(field).map(|ty| (field, ty)))
                .ok_or_else(|| Error::Parse("struct getelementptr index out of range".into()))?;
            let mut offset: u64 = 0;
            for ty in &fields[..field.0] {
                let align = type_align(ty, layout)?;
                offset = offset.div_ceil(align) * align + type_size(ty, layout)?;
            }
            let align = type_align(field.1, layout)?;
            offset = offset.div_ceil(align) * align;
            Ok((offset, field.1.clone(), true))
        }
        scalar => Ok((type_size(scalar, layout)?, scalar.clone(), false)),
    }
}

fn parse_predicate(
    predicate: &str,
    vocabulary: &[Predicate],
    op: &str,
) -> Result<Predicate, Error> {
    Predicate::parse(predicate)
        .filter(|parsed| vocabulary.contains(parsed))
        .ok_or_else(|| Error::Unsupported(format!("{op} {predicate}")))
}
