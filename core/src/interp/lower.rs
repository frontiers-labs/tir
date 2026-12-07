use std::collections::BTreeMap;
use std::fmt;

use super::*;
use crate::builtin::{AddiOp, CmpiOp, ConstantOp, SubiOp};
use crate::cfg::{BranchOp, CondBranchOp, SwitchOp};
use crate::expr::ExprView;
use crate::func::{CallOp, FuncOp, ReturnOp};
use crate::ptr::LoadOp;
use crate::ub::TrapOp;
use crate::{BlockId, Context, Operation, TypeId, ValueId};

/// Failure to represent a TIR operation or verify its resulting program.
#[derive(Debug)]
pub enum BuildError {
    Unsupported(String),
    InvalidProgram(VerifyError),
}

impl fmt::Display for BuildError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Unsupported(reason) => f.write_str(reason),
            Self::InvalidProgram(err) => write!(f, "{err:?}"),
        }
    }
}

impl std::error::Error for BuildError {}

type Result<T> = std::result::Result<T, BuildError>;

/// Compile a TIR function and its direct callees. The entry function is `Func(0)`.
pub fn build(entry: &FuncOp) -> Result<Program> {
    let ctx = &entry.handle().context;
    crate::check_types(ctx).map_err(|err| BuildError::Unsupported(err.to_string()))?;

    let mut funcs = vec![entry.clone()];
    let mut seen = BTreeMap::new();
    seen.insert(entry.id(), Func(0));

    // Discover directly called functions in the same module.
    let mut cursor = 0;
    while cursor < funcs.len() {
        let f = funcs[cursor].clone();
        cursor += 1;
        let region = f.body_region();
        for block in region.iter() {
            for op_id in block.op_ids() {
                let op = ctx.get_op(op_id);
                if let Some(call) = op.as_op::<CallOp>() {
                    let callee_val = call.callee();
                    if let Some(def_op) = ctx.view().get_value(callee_val).defining_op()
                        && let Some(callee_fn) = ctx.get_op(def_op).as_op::<FuncOp>()
                        && !seen.contains_key(&callee_fn.id())
                    {
                        let idx = Func(funcs.len() as u32);
                        seen.insert(callee_fn.id(), idx);
                        funcs.push(callee_fn);
                    }
                }
            }
        }
    }

    let mut builder = Builder::default();
    for f in funcs {
        let lowered = lower_function(ctx, &f, &seen, &mut builder.constants)?;
        builder.functions.push(lowered);
    }
    builder.build().map_err(BuildError::InvalidProgram)
}

fn width(ctx: &Context, ty: TypeId) -> Result<u32> {
    ctx.terms()
        .int_width(ty)
        .and_then(|w| u32::try_from(w).ok())
        .filter(|&w| w > 0)
        .ok_or_else(|| {
            BuildError::Unsupported(format!(
                "expected a VM integer, found {}",
                ctx.registry().type_to_string(ty)
            ))
        })
}

fn lower_function(
    ctx: &Context,
    func: &FuncOp,
    funcs: &BTreeMap<crate::OpId, Func>,
    constants: &mut Vec<APInt>,
) -> Result<Function> {
    if func.has_result_address() {
        return Err(BuildError::Unsupported(
            "indirect return not supported".into(),
        ));
    }
    let result_width = width(ctx, func.ret_type())?;
    let pointer_width =
        crate::layout::DataLayout::for_op(ctx, func.id()).and_then(|l| l.pointer_size());

    let region = func.body_region();
    let block_list: Vec<_> = region.iter().collect();
    if block_list.is_empty() {
        return Err(BuildError::Unsupported("function has no blocks".into()));
    }
    let block_ids: BTreeMap<BlockId, u32> = block_list
        .iter()
        .enumerate()
        .map(|(i, b)| (b.id(), i as u32))
        .collect();

    let mut widths: Vec<u32> = Vec::new();
    let mut reg_map: BTreeMap<ValueId, Reg> = BTreeMap::new();

    let mut value_reg = |v: ValueId| -> Result<Reg> {
        if let Some(&r) = reg_map.get(&v) {
            return Ok(r);
        }
        let ty = ctx.view().get_value(v).ty();
        let w = if crate::ptr::PtrType::view(ctx, ty).is_some() {
            pointer_width.ok_or_else(|| {
                BuildError::Unsupported(
                    "pointer argument needs a layout with a pointer width".into(),
                )
            })?
        } else {
            width(ctx, ty)?
        };
        let r = Reg(widths.len() as u32);
        widths.push(w);
        reg_map.insert(v, r);
        Ok(r)
    };

    let mut f = Function {
        widths: Vec::new(),
        result_width,
        blocks: Vec::new(),
        edges: Vec::new(),
        args: Vec::new(),
    };

    let push_edge = |f: &mut Function, dest: BlockId, args: Vec<Reg>| -> Result<EdgeId> {
        let &block = block_ids
            .get(&dest)
            .ok_or_else(|| BuildError::Unsupported("edge leaves function".into()))?;
        let args_id = Args(f.args.len() as u32);
        f.args.push(args);
        let edge_id = EdgeId(f.edges.len() as u32);
        f.edges.push(Edge {
            block,
            args: args_id,
        });
        Ok(edge_id)
    };

    for block in &block_list {
        let mut params = Vec::new();
        for arg in block.arguments() {
            params.push(value_reg(arg.id())?);
        }
        let mut code = Vec::new();
        for op_id in block.op_ids() {
            let op = ctx.get_op(op_id);
            match op.kind() {
                k if k == ConstantOp::native_identity() => {
                    let res = op.results()[0];
                    let dst = value_reg(res)?;
                    let w = u64::from(width(ctx, ctx.view().get_value(res).ty())?);
                    let bits = match op.operand_view(0) {
                        Some(ExprView::Int(i)) => APInt::new_signed(w, i),
                        Some(ExprView::Bits(b)) => b,
                        Some(ExprView::Bool(b)) => APInt::new(w, u64::from(b)),
                        _ => {
                            return Err(BuildError::Unsupported(
                                "expected integer constant".into(),
                            ));
                        }
                    };
                    let idx = Const(constants.len() as u32);
                    constants.push(bits);
                    code.push(Inst::Constant(dst, idx));
                }
                k if k == AddiOp::native_identity() => {
                    let dst = value_reg(op.results()[0])?;
                    let ops = op.operands();
                    code.push(Inst::Add(dst, value_reg(ops[0])?, value_reg(ops[1])?));
                }
                k if k == SubiOp::native_identity() => {
                    let dst = value_reg(op.results()[0])?;
                    let ops = op.operands();
                    code.push(Inst::Sub(dst, value_reg(ops[0])?, value_reg(ops[1])?));
                }
                k if k == CmpiOp::native_identity() => {
                    let dst = value_reg(op.results()[0])?;
                    let ops = op.operands();
                    let l = value_reg(ops[0])?;
                    let r = value_reg(ops[1])?;
                    let pred = match op.operand_view(2) {
                        Some(ExprView::Term { args, .. }) if !args.is_empty() => {
                            match ctx.view().expr(args[0]) {
                                ExprView::String(s) => ctx.resolve(s),
                                _ => String::new(),
                            }
                        }
                        _ => String::new(),
                    };
                    match pred.as_str() {
                        "eq" => code.push(Inst::Eq(dst, l, r)),
                        "ult" => code.push(Inst::Ult(dst, l, r)),
                        other => {
                            return Err(BuildError::Unsupported(format!(
                                "unsupported cmpi predicate `{other}`"
                            )));
                        }
                    }
                }
                k if k == LoadOp::native_identity() => {
                    let dst = value_reg(op.results()[0])?;
                    let ptr = value_reg(op.operands()[0])?;
                    code.push(Inst::Load(dst, ptr));
                }
                k if k == CallOp::native_identity() => {
                    let call = op.clone().as_op::<CallOp>().unwrap();
                    let callee_def = ctx
                        .view()
                        .get_value(call.callee())
                        .defining_op()
                        .and_then(|id| funcs.get(&id).copied())
                        .ok_or_else(|| {
                            BuildError::Unsupported("indirect or external call".into())
                        })?;
                    let call_args: Vec<Reg> = call
                        .args()
                        .into_iter()
                        .map(&mut value_reg)
                        .collect::<Result<_>>()?;
                    let args_id = Args(f.args.len() as u32);
                    f.args.push(call_args);
                    let dst = value_reg(op.results()[0])?;
                    code.push(Inst::Call(dst, callee_def, args_id));
                }
                k if k == BranchOp::native_identity() => {
                    let br = op.clone().as_op::<BranchOp>().unwrap();
                    let args: Vec<Reg> = br
                        .dest_args()
                        .into_iter()
                        .map(&mut value_reg)
                        .collect::<Result<_>>()?;
                    let e = push_edge(&mut f, br.dest(), args)?;
                    code.push(Inst::Jump(e));
                }
                k if k == CondBranchOp::native_identity() => {
                    let cbr = op.clone().as_op::<CondBranchOp>().unwrap();
                    let cond = value_reg(cbr.condition())?;
                    let t_args: Vec<Reg> = cbr
                        .true_args()
                        .into_iter()
                        .map(&mut value_reg)
                        .collect::<Result<_>>()?;
                    let f_args: Vec<Reg> = cbr
                        .false_args()
                        .into_iter()
                        .map(&mut value_reg)
                        .collect::<Result<_>>()?;
                    let te = push_edge(&mut f, cbr.true_dest(), t_args)?;
                    let fe = push_edge(&mut f, cbr.false_dest(), f_args)?;
                    code.push(Inst::Branch(cond, te, fe));
                }
                k if k == ReturnOp::native_identity() => {
                    let ret = op.clone().as_op::<ReturnOp>().unwrap();
                    let val = ret
                        .returned_value()
                        .ok_or_else(|| BuildError::Unsupported("void return".into()))?;
                    code.push(Inst::Return(value_reg(val)?));
                }
                k if k == TrapOp::native_identity() => code.push(Inst::Trap),
                k if k == SwitchOp::native_identity() => {
                    let _ = op.clone().as_op::<SwitchOp>();
                    return Err(BuildError::Unsupported("cfg.switch in interp".into()));
                }
                _ => {
                    return Err(BuildError::Unsupported(format!(
                        "unsupported {} at operation {}",
                        op.schema().map_or("<op>", |s| s.desc.name),
                        op_id.number()
                    )));
                }
            }
        }
        f.blocks.push(Block { params, code });
    }
    f.widths = widths;
    Ok(f)
}
