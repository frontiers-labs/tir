//! Lower the [`ast`] into TIR, targeting the `builtin` and `ptr` dialects.
//! Instructions the parser flagged as [`ast::Inst::Unsupported`] — and any
//! construct with no TIR equivalent today — produce an error rather than a
//! silent drop.

use std::collections::HashMap;
use tir::BlockHandle;

use tir::attributes::{AttributeValue, Predicate};
use tir::builtin::{self, FloatType, FnType, IntegerType, UnitType, VarArgsType, ops as bops};
use tir::cfg::ops as cbops;
use tir::fp::{self, BinaryOp};
use tir::func::ops as func_ops;
use tir::ptr::{PtrType, ops as pops};
use tir::{Context, Operand, Operation, TypeId, ValueId};

use crate::ast::{self, BinOp, CastOp, Inst, Type};
use crate::error::Error;

/// Lower an LLVM module using the selected target's data layout when supplied.
/// Without a target layout, pointers retain the importer's 64-bit default.
pub fn import(
    context: &Context,
    module: &ast::Module,
    data_layout: Option<&AttributeValue>,
    target_env: Option<&AttributeValue>,
) -> Result<builtin::ModuleOp, Error> {
    let mut m = bops::module(context, None);
    if let Some(spec) = data_layout {
        m = m.attr(tir::LAYOUT_SPEC, spec.clone());
    }
    if let Some(env) = target_env {
        m = m.attr(tir::TARGET_ENV, env.clone());
    }
    let m = m.build();
    let builder = m.body();
    let mut callees = Callees::new(builder.clone());
    let layout = Layout {
        named: module.named_types.iter().cloned().collect(),
        pointer_width: data_layout
            .and_then(|layout| tir::DataLayout::from_value(context, layout))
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
        let mut op = func_ops::func(
            context,
            func.name.as_str(),
            ret_ty,
            FnType::new(context, &parameters, ret_ty),
            Some(region.id()),
        )
        .defined_arguments(&defined_args);
        if let Some(signed) = func.signed_return_extension {
            op = op.attr(
                "return_extend_signed",
                tir::attributes::AttributeValue::Bool(signed),
            );
        }
        let op = op.at(builder.end()).build();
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
    bops::module_end(context).at(builder.end()).build();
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
            by_name: HashMap::new(),
        }
    }

    fn define(&mut self, name: &str, value: ValueId) {
        self.by_name.insert(name.to_string(), value);
    }

    fn value(&mut self, context: &Context, name: &str, args: &[TypeId], ret: TypeId) -> ValueId {
        if let Some(&value) = self.by_name.get(name) {
            return value;
        }
        let declaration = tir::func::declare_op(context, name, ret, args);
        let value = declaration.fn_value();
        context
            .builder()
            .insert(self.module_body.end(), declaration.id());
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
    let mut values = HashMap::new();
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
                let relocations = symbols
                    .iter()
                    .enumerate()
                    .map(|(index, symbol)| {
                        AttributeValue::Dict(Box::new(std::collections::BTreeMap::from([
                            (
                                "offset".into(),
                                AttributeValue::UInt(index as u64 * pointer_bytes),
                            ),
                            ("symbol".into(), AttributeValue::Str(symbol.clone().into())),
                            ("addend".into(), AttributeValue::Int(0)),
                            ("width".into(), AttributeValue::UInt(pointer_bytes)),
                        ])))
                    })
                    .collect::<Vec<_>>();
                bops::global_bytes(context, &global.name, bytes, global.align)
                    .attr("relocations", AttributeValue::Array(relocations.into()))
            }
            ast::GlobalInitializer::SymbolDifferences(differences) => {
                let entries = differences
                    .iter()
                    .enumerate()
                    .map(|(index, difference)| {
                        AttributeValue::Dict(Box::new(std::collections::BTreeMap::from([
                            ("offset".into(), AttributeValue::UInt(index as u64 * 4)),
                            (
                                "symbol".into(),
                                AttributeValue::Str(difference.symbol.clone().into()),
                            ),
                            (
                                "base".into(),
                                AttributeValue::Str(difference.base.clone().into()),
                            ),
                            ("width".into(), AttributeValue::UInt(4)),
                        ])))
                    })
                    .collect::<Vec<_>>();
                bops::global_bytes(context, &global.name, vec![0; size as usize], global.align)
                    .attr("symbol_differences", AttributeValue::Array(entries.into()))
            }
        };
        if global.private {
            builder = builder.attr(
                "sym_visibility",
                AttributeValue::Str("private".to_string().into()),
            );
        }
        if global.constant {
            builder = builder.attr("section", AttributeValue::Str(".rodata".to_string().into()));
        }
        let op = builder.at(body.end()).build();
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
    let mut values: HashMap<String, ValueId> = HashMap::new();
    for (param, value) in func.params.iter().zip(&entry_args) {
        values.insert(param.name.clone(), value.id());
    }

    // Pre-create every block and phi result so branches and phis can resolve
    // targets and phi values without back-patching.
    let mut blocks: Vec<BlockHandle> = Vec::new();
    let mut by_label: HashMap<String, BlockHandle> = HashMap::new();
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
                        bops::fn_to_ptr(context, function, PtrType::opaque(context))
                            .at(body.end())
                            .build()
                            .result()
                    }
                },
                ast::Operand::Null => pops::null(context, PtrType::opaque(context))
                    .at(body.end())
                    .build()
                    .result(),
                ast::Operand::Undef => match $ty {
                    Type::Ptr(_) => pops::null(context, PtrType::opaque(context))
                        .at(body.end())
                        .build()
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
            let width = match ty {
                Type::Float(width @ (32 | 64)) => *width,
                _ => return Err(Error::Unsupported("fneg type".into())),
            };
            let bits_ty = IntegerType::new(context, u64::from(width));
            // LLVM fneg flips the sign bit, including for zero and NaN.
            let bits = bops::bitcast(context, input, bits_ty)
                .at(body.end())
                .build()
                .result();
            let sign = constant(context, body, 1_i64 << (width - 1), bits_ty);
            let negated = bops::xori(context, bits, sign, bits_ty)
                .at(body.end())
                .build()
                .result();
            let op = bops::bitcast(context, negated, lower_type(context, ty)?)
                .at(body.end())
                .build();
            values.insert(result.clone(), op.result());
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
            let predicate = parse_predicate(
                if pred == "ult" { "oge" } else { pred },
                Predicate::FLOAT,
                "fcmp",
            )?;
            let op = fp::CmpOpBuilder::new(context)
                .lhs(lhs)
                .rhs(rhs)
                .predicate(predicate)
                .result_type(IntegerType::new(context, 1))
                .at(body.end())
                .build();
            let comparison = op.result();
            let value = if pred == "ult" {
                bops::xori(
                    context,
                    comparison,
                    constant(context, body, 1, IntegerType::new(context, 1)),
                    IntegerType::new(context, 1),
                )
                .at(body.end())
                .build()
                .result()
            } else {
                comparison
            };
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
            let o = pops::alloca(context, bytes, align, PtrType::opaque(context))
                .at(body.end())
                .build();
            values.insert(result.clone(), o.result());
        }
        Inst::Load { result, ty, ptr } => {
            let p = val!(ptr, &Type::Ptr(None));
            let o = pops::load(context, p, lower_type(context, ty)?)
                .at(body.end())
                .build();
            values.insert(result.clone(), o.result());
        }
        Inst::Store { ty, value, ptr } => {
            let v = val!(value, ty);
            let p = val!(ptr, &Type::Ptr(None));
            pops::store(context, v, p).at(body.end()).build();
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
                func_ops::r#return(context, Operand::none())
                    .at(body.end())
                    .build();
            }
            Some((ty, op)) => {
                let v = val!(op, ty);
                func_ops::r#return(context, v).at(body.end()).build();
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
            let arg_types: Vec<_> = arg_ids
                .iter()
                .map(|&arg| context.view().get_value(arg).ty())
                .collect();
            let signature = FnType::new(context, &arg_types, ret_ty);
            let callee = match callee {
                ast::Operand::Global(name) => {
                    let declared = function_types.get(name);
                    let mut params = declared
                        .map(|(params, _, _)| {
                            params
                                .iter()
                                .map(|ty| lower_type(context, ty))
                                .collect::<Result<Vec<_>, _>>()
                        })
                        .transpose()?
                        .unwrap_or_else(|| arg_types.clone());
                    if declared.is_some_and(|(_, _, variadic)| *variadic) {
                        params.push(VarArgsType::new(context));
                    }
                    callees.value(context, name.as_str(), &params, ret_ty)
                }
                ast::Operand::Ref(name) => {
                    let address = *values
                        .get(name)
                        .ok_or_else(|| Error::UndefinedValue(name.clone()))?;
                    bops::ptr_to_fn(context, address, signature)
                        .at(body.end())
                        .build()
                        .result()
                }
                _ => return Err(Error::Unsupported("invalid call target".into())),
            };
            let mut call = func_ops::call(context, callee, arg_ids, ret_ty);
            if args.iter().any(|arg| arg.signed_extension.is_some()) {
                use tir::attributes::AttributeValue;
                let extensions = args
                    .iter()
                    .map(|arg| {
                        AttributeValue::Int(match arg.signed_extension {
                            Some(true) => 1,
                            Some(false) => 2,
                            None => 0,
                        })
                    })
                    .collect::<Vec<_>>();
                call = call.attr(
                    "abi_argument_extensions",
                    AttributeValue::Array(extensions.into()),
                );
            }
            let o = call.at(body.end()).build();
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
            Ok($builder(context, lhs, rhs, ty)
                .at(body.end())
                .build()
                .result())
        }};
    }
    let fp = match kind {
        BinOp::Add => return integer!(bops::addi),
        BinOp::Sub => return integer!(bops::subi),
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
        || view.get_value(lhs).ty() != ty
        || view.get_value(rhs).ty() != ty
    {
        return Err(Error::Parse(
            "floating arithmetic operands must match their declared float type".into(),
        ));
    }
    Ok(fp.materialize(context, body, lhs, rhs))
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
    cbops::br(context, args, target).at(body.end()).build();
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
    let true_block = by_label
        .get(if_true)
        .ok_or_else(|| Error::UndefinedBlock(if_true.into()))?
        .id();
    let false_block = by_label
        .get(if_false)
        .ok_or_else(|| Error::UndefinedBlock(if_false.into()))?
        .id();
    let true_args = phi_arguments(context, body, if_true, current_label, phis, values, globals)?;
    let false_args = phi_arguments(
        context,
        body,
        if_false,
        current_label,
        phis,
        values,
        globals,
    )?;
    cbops::cond_br(
        context,
        condition,
        true_args,
        false_args,
        true_block,
        false_block,
    )
    .at(body.end())
    .build();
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
    tir::cfg::SwitchOpBuilder::new(context)
        .selector(selector)
        .successors(cases, successor(default)?)
        .at(body.end())
        .build();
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
        pops::memcpy(context, args[0], args[1], args[2])
            .at(body.end())
            .build();
        return Ok(None);
    }
    if name.starts_with("llvm.memset.") {
        pops::memset(context, args[0], args[1], args[2])
            .at(body.end())
            .build();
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
        let address = pops::ptradd(context, args[0], offset, PtrType::opaque(context))
            .at(body.end())
            .build()
            .result();
        let relative = pops::load(context, address, IntegerType::new(context, 32))
            .at(body.end())
            .build()
            .result();
        let relative = resize_signed(context, body, relative, offset_ty);
        return Ok(Some(
            pops::ptradd(context, args[0], relative, ret_ty)
                .at(body.end())
                .build()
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
    match width(context.view().get_value(value).ty()).cmp(&width(ty)) {
        std::cmp::Ordering::Less if signed => bops::extsi(context, value, ty)
            .at(body.end())
            .build()
            .result(),
        std::cmp::Ordering::Less => bops::extui(context, value, ty)
            .at(body.end())
            .build()
            .result(),
        std::cmp::Ordering::Greater => bops::trunci(context, value, ty)
            .at(body.end())
            .build()
            .result(),
        std::cmp::Ordering::Equal => value,
    }
}

fn constant(context: &Context, body: &BlockHandle, value: i64, ty: TypeId) -> ValueId {
    bops::constant(context, value, ty)
        .at(body.end())
        .build()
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
    Ok(bops::bitcast(context, bits, ty)
        .at(body.end())
        .build()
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
            let null = pops::null(context, PtrType::opaque(context))
                .at(body.end())
                .build();
            if_true = pops::ptrdiff(context, if_true, null.result(), int_ty)
                .at(body.end())
                .build()
                .result();
            if_false = pops::ptrdiff(context, if_false, null.result(), int_ty)
                .at(body.end())
                .build()
                .result();
            int_ty
        }
        Type::Float(width) => {
            let int_ty = IntegerType::new(context, u64::from(*width));
            if_true = bops::bitcast(context, if_true, int_ty)
                .at(body.end())
                .build()
                .result();
            if_false = bops::bitcast(context, if_false, int_ty)
                .at(body.end())
                .build()
                .result();
            int_ty
        }
        Type::Int(_) => result_ty,
        _ => return Err(Error::Unsupported("aggregate select".into())),
    };
    let mask = if context.view().get_value(cond).ty() == work_ty {
        cond
    } else {
        bops::extsi(context, cond, work_ty)
            .at(body.end())
            .build()
            .result()
    };
    let selected_true = bops::andi(context, if_true, mask, work_ty)
        .at(body.end())
        .build()
        .result();
    let inverted = bops::xori(context, mask, constant(context, body, -1, work_ty), work_ty)
        .at(body.end())
        .build()
        .result();
    let selected_false = bops::andi(context, if_false, inverted, work_ty)
        .at(body.end())
        .build()
        .result();
    let selected = bops::ori(context, selected_true, selected_false, work_ty)
        .at(body.end())
        .build()
        .result();
    Ok(match ty {
        Type::Ptr(_) => {
            let null = pops::null(context, PtrType::opaque(context))
                .at(body.end())
                .build();
            pops::ptradd(context, null.result(), selected, result_ty)
                .at(body.end())
                .build()
                .result()
        }
        Type::Float(_) => bops::bitcast(context, selected, result_ty)
            .at(body.end())
            .build()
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
            .lhs(lhs)
            .rhs(rhs)
            .predicate(predicate)
            .result_type(result_ty)
            .at(body.end())
            .build()
            .result()
    } else {
        bops::CmpIOpBuilder::new(context)
            .lhs(lhs)
            .rhs(rhs)
            .predicate(predicate)
            .result_type(result_ty)
            .at(body.end())
            .build()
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
    macro_rules! append {
        ($builder:expr) => {{ $builder.at(body.end()).build().result() }};
    }
    match cast {
        CastOp::SExt => append!(bops::extsi(context, input, result_ty)),
        CastOp::ZExt => append!(bops::extui(context, input, result_ty)),
        CastOp::Trunc => append!(bops::trunci(context, input, result_ty)),
        // Both casts zero-extend or truncate between the integer and the
        // pointer-sized address, which `ptr.ptrdiff` and `ptr.ptradd` take.
        CastOp::PtrToInt => {
            let null = append!(pops::null(context, PtrType::opaque(context)));
            let address_ty = IntegerType::new(context, u64::from(layout.pointer_width));
            let address = append!(pops::ptrdiff(context, input, null, address_ty));
            resize_unsigned(context, body, address, result_ty)
        }
        CastOp::IntToPtr => {
            let address_ty = IntegerType::new(context, u64::from(layout.pointer_width));
            let address = resize_unsigned(context, body, input, address_ty);
            let null = append!(pops::null(context, PtrType::opaque(context)));
            append!(pops::ptradd(context, null, address, result_ty))
        }
        CastOp::SIToFP | CastOp::UIToFP => {
            if cast == CastOp::SIToFP || non_negative {
                append!(fp::from_si(context, input, result_ty))
            } else if layout.pointer_width == 64
                && IntegerType::view(context, context.view().get_value(input).ty())
                    .is_some_and(|ty| ty.width() < 64)
            {
                let wide = append!(bops::extui(context, input, IntegerType::new(context, 64)));
                append!(fp::from_si(context, wide, result_ty))
            } else {
                append!(fp::from_ui(context, input, result_ty))
            }
        }
        CastOp::FPToSI => append!(fp::to_si(context, input, result_ty)),
        CastOp::FPToUI
            if layout.pointer_width == 64
                && IntegerType::view(context, result_ty).is_some_and(|ty| ty.width() < 64) =>
        {
            // Every defined narrow unsigned result fits in the signed wide conversion.
            let wide = append!(fp::to_si(context, input, IntegerType::new(context, 64)));
            append!(bops::trunci(context, wide, result_ty))
        }
        CastOp::FPToUI => append!(fp::to_ui(context, input, result_ty)),
        CastOp::FPExt | CastOp::FPTrunc => append!(fp::convert(context, input, result_ty)),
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
        .flat_map(|insts| insts.iter())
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
                    let op = pops::null(context, PtrType::opaque(context))
                        .at(body.end())
                        .build();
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
            bops::muli(context, index, scale, offset_ty)
                .at(body.end())
                .build()
                .result()
        };
        offset = Some(match offset {
            Some(offset) => bops::addi(context, offset, term, offset_ty)
                .at(body.end())
                .build()
                .result(),
            None => term,
        });
        current = next;
    }
    let mut address = base;
    // A previously lowered GEP leaves its literal byte displacement outermost.
    // Combine that displacement here so the next dynamic index precedes it.
    let view = context.view();
    if let Some(definition) = view.get_value(base).defining_op()
        && let Some(add) = context.get_op(definition).as_op::<tir::ptr::PtrAddOp>()
        && view.get_value(add.operands()[1]).ty() == offset_ty
        && let Some(definition) = view.get_value(add.operands()[1]).defining_op()
        && let Some(literal) = context.get_op(definition).as_op::<builtin::ConstantOp>()
        && let Some(AttributeValue::Int(value)) = literal.attr("value")
    {
        address = add.operands()[0];
        literal_offset = literal_offset.wrapping_add(value);
    }
    if let Some(offset) = offset {
        address = pops::ptradd(context, address, offset, PtrType::opaque(context))
            .at(body.end())
            .build()
            .result();
    }
    if literal_offset != 0 {
        let literal = constant(context, body, literal_offset, offset_ty);
        address = pops::ptradd(context, address, literal, PtrType::opaque(context))
            .at(body.end())
            .build()
            .result();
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
