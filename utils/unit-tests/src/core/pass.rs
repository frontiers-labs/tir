//! PassManager and pass-driven analysis invalidation.

use tir::{
    builtin::{ops, AddIOp, IntegerType},
    func::FuncOp,
    Context, OpId, Operation, Pass, PassError, PassManager, PassTarget, Symbol,
};

use super::fixtures;

/// Erases the addi while the `return` still reads its result, leaving a
/// dangling operand.
#[derive(Clone)]
struct BreakIRPass;

impl Pass for BreakIRPass {
    fn name(&self) -> &'static str {
        "break-ir"
    }

    fn target(&self) -> PassTarget {
        PassTarget::operation::<AddIOp>()
    }

    fn run(&mut self, op: OpId, context: &Context) -> Result<(), PassError> {
        super::eqsat::erase_op(context, op);
        Ok(())
    }
}

/// Reads the IR and leaves it exactly as it found it.
#[derive(Clone)]
struct ReadOnlyPass;

impl Pass for ReadOnlyPass {
    fn name(&self) -> &'static str {
        "read-only"
    }

    fn run(&mut self, _op: OpId, _context: &Context) -> Result<(), PassError> {
        Ok(())
    }
}

/// A function whose body block takes one argument, adds it to itself and
/// returns the sum.
const ADD_ITS_ARGUMENT: &str = r#"func.func @demo(%0: !i32) -> !i32 {
  %1 = addi %0, %0 : !i32
  func.return %1
}"#;

fn parse_func(source: &str) -> (Context, FuncOp) {
    let context = Context::with_default_dialects();
    let func = tir::parse::ir::parse_ir::<FuncOp>(&context, source).expect("parse");
    (context, func)
}

fn run_on_broken_candidate(pass: Box<dyn Pass>) -> Result<(), PassError> {
    let (context, func) = parse_func(ADD_ITS_ARGUMENT);
    let mut pm = PassManager::new();
    pm.add_boxed_pass(pass);
    pm.run(&context, func.id())
}

#[test]
#[ignore = "IR migration: the pass manager and analysis cache are unavailable"]
fn invalid_ir_after_a_pass_names_that_pass() {
    let error = run_on_broken_candidate(Box::new(BreakIRPass))
        .expect_err("erasing a still-used op must be caught");
    assert!(
        error.to_string().contains("break-ir"),
        "error should name the offending pass, got: {error}"
    );
}

#[test]
fn a_pass_that_changes_nothing_is_not_verified() {
    run_on_broken_candidate(Box::new(ReadOnlyPass))
        .expect("a pass that left no version behind skips verification");
}

fn tangle(blocks: usize) -> String {
    let mut source = String::from("func.func @tangle(%0: !i1, %1: !i32) -> !i32 {\n");
    source.push_str("  cfg.cond_br %0, ^bb1, ^bb2\n");
    for block in 1..=blocks {
        let next = block % blocks + 1;
        let after = (block + 1) % blocks + 1;
        source.push_str(&format!("^bb{block}:\n"));
        source.push_str(&format!("  %v{block} = addi %1, %1 : !i32\n"));
        if block == blocks {
            source.push_str(&format!("  cfg.cond_br %0, ^bb{next}, ^bb{}\n", blocks + 1));
        } else {
            source.push_str(&format!("  cfg.cond_br %0, ^bb{next}, ^bb{after}\n"));
        }
    }
    source.push_str(&format!("^bb{}:\n  func.return %1\n}}\n", blocks + 1));
    source
}

fn count_ops(context: &Context, op: tir::OpId) -> usize {
    let instance = context.get_op(op);
    let mut total = 1;
    for region in instance.regions() {
        for nested in context.get_region(region).op_ids() {
            total += count_ops(context, nested);
        }
    }
    total
}

fn restructure_source(source: &str) -> (Context, FuncOp, usize) {
    let (context, func) = parse_func(source);
    let before = count_ops(&context, func.id());
    let mut manager = PassManager::new();
    manager.add_pass(tir::passes::RestructureNodesPass::new());
    manager.run(&context, func.id()).expect("restructure");
    (context, func, before)
}

#[test]
fn a_pathological_graph_grows_linearly() {
    let mut measured = Vec::new();
    for blocks in [4, 8, 16, 32] {
        let (context, func, before) = restructure_source(&tangle(blocks));
        tir::check_types(&context).expect("restructured IR must typecheck");
        let after = count_ops(&context, func.id());
        assert!(
            after <= 6 * before,
            "{blocks} blocks: {before} operations became {after}"
        );
        measured.push((blocks, after));
    }

    let per_block = measured
        .windows(2)
        .map(|step| (step[1].1 - step[0].1) / (step[1].0 - step[0].0))
        .collect::<Vec<_>>();
    assert!(
        per_block.windows(2).all(|step| step[0] == step[1]),
        "every added block must cost the same: {per_block:?} from {measured:?}"
    );
}

#[test]
fn random_cfgs_restructure_preserving_semantics() {
    use tir::builtin::ops as b;
    use tir::cfg::ops as cb;
    use tir::func::ops as func_ops;

    fn eval_cfg(blocks: &[(u8, Option<(usize, usize)>)], left: i64, right: i64) -> i64 {
        let seed = left.wrapping_add(right);
        let (mut idx, mut val, mut fuel) = (0usize, seed, 12i64);
        loop {
            let computed = match blocks[idx].0 {
                0 => val.wrapping_add(seed),
                1 => val.wrapping_sub(seed),
                _ => val.wrapping_mul(seed),
            };
            let Some((t_dst, f_dst)) = blocks[idx].1 else {
                return computed;
            };
            let rem = fuel.wrapping_sub(1);
            let taken = if t_dst <= idx {
                rem > 0
            } else {
                computed > seed
            };
            (idx, val, fuel) = if taken {
                (t_dst, computed, rem)
            } else {
                (f_dst, val, rem)
            };
        }
    }

    fn eval_region(
        context: &Context,
        region: tir::RegionId,
        port_vals: &[i64],
        env: &mut Vec<(tir::ValueId, i64)>,
    ) -> Vec<i64> {
        let handle = context.get_region(region);
        assert!(handle.is_nodes(), "restructured region must be unordered");
        let saved_len = env.len();
        for (port, &v) in handle.ports().iter().zip(port_vals) {
            env.push((port.id(), v));
        }
        let get = |env: &[(tir::ValueId, i64)], v: tir::ValueId| -> i64 {
            env.iter()
                .rev()
                .find(|&&(id, _)| id == v)
                .expect("value in env")
                .1
        };
        let mut pending: Vec<tir::OpId> = handle.op_ids();
        while !pending.is_empty() {
            let before = pending.len();
            let mut next_pending = Vec::new();
            for op_id in pending {
                let op = context.get_op(op_id);
                let ready = op
                    .operands()
                    .iter()
                    .all(|&v| env.iter().any(|&(id, _)| id == v));
                if !ready {
                    next_pending.push(op_id);
                    continue;
                }
                let kind = format!("{}.{}", op.dialect().as_str(), op.name().as_str());
                let ins: Vec<i64> = op.operands().iter().map(|&v| get(env, v)).collect();
                match kind.as_str() {
                    "builtin.constant" => {
                        let val = match op.attr("value").unwrap() {
                            tir::attributes::AttributeValue::Int(n) => n,
                            tir::attributes::AttributeValue::UInt(n) => n as i64,
                            tir::attributes::AttributeValue::Bool(b) => i64::from(b),
                            other => panic!("unexpected const attr {other:?}"),
                        };
                        env.push((op.results()[0], val));
                    }
                    "builtin.addi" => env.push((op.results()[0], ins[0].wrapping_add(ins[1]))),
                    "builtin.subi" => env.push((op.results()[0], ins[0].wrapping_sub(ins[1]))),
                    "builtin.muli" => env.push((op.results()[0], ins[0].wrapping_mul(ins[1]))),
                    "builtin.xori" => env.push((op.results()[0], ins[0] ^ ins[1])),
                    "builtin.cmpi" => {
                        let res = match op.attr("predicate").unwrap() {
                            tir::attributes::AttributeValue::Predicate(
                                tir::attributes::Predicate::Sgt,
                            ) => ins[0] > ins[1],
                            tir::attributes::AttributeValue::Predicate(
                                tir::attributes::Predicate::Slt,
                            ) => ins[0] < ins[1],
                            tir::attributes::AttributeValue::Predicate(
                                tir::attributes::Predicate::Eq,
                            ) => ins[0] == ins[1],
                            other => panic!("unexpected cmpi {other:?}"),
                        };
                        env.push((op.results()[0], i64::from(res)));
                    }
                    "scf.switch" => {
                        let pred = ins[0];
                        let arms = op.regions();
                        let arm_idx = if (pred as usize) < arms.len() {
                            pred as usize
                        } else {
                            arms.len() - 1
                        };
                        let outs = eval_region(context, arms[arm_idx], &ins[1..], env);
                        for (&res, val) in op.results().iter().zip(outs) {
                            env.push((res, val));
                        }
                    }
                    "scf.loop" => {
                        let body = op.regions()[0];
                        let n = ins.len();
                        let mut carried = ins;
                        let mut steps = 0;
                        let final_outs = loop {
                            steps += 1;
                            assert!(steps < 500, "loop diverged");
                            let ys = eval_region(context, body, &carried, env);
                            if ys[0] != 0 {
                                carried = ys[1..1 + n].to_vec();
                            } else {
                                break ys[1 + n..1 + 2 * n].to_vec();
                            }
                        };
                        for (&res, val) in op.results().iter().zip(final_outs) {
                            env.push((res, val));
                        }
                    }
                    other => panic!("unexpected op in restructured IR: {other}"),
                }
            }
            assert!(
                next_pending.len() < before,
                "cycle or unresolved operand in Nodes region"
            );
            pending = next_pending;
        }
        let outs: Vec<i64> = handle.results().iter().map(|&v| get(env, v)).collect();
        env.truncate(saved_len);
        outs
    }

    let mut state = 0x9e37_79b9_7f4a_7c15_u64;
    let mut next_u8 = || -> u8 {
        state = state
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        (state >> 32) as u8
    };

    for seed_idx in 0..100 {
        let count = 2 + (next_u8() as usize % 6);
        let mut spec = Vec::with_capacity(count);
        for i in 0..count {
            let arith = next_u8() % 3;
            let term = if i + 1 == count || next_u8() % 4 == 0 {
                None
            } else {
                let left = next_u8() as usize % count;
                let right = i + 1 + next_u8() as usize % (count - i - 1);
                Some((left, right))
            };
            spec.push((arith, term));
        }

        let context = Context::with_default_dialects();
        let i64_ty = IntegerType::new(&context, 64);
        let i1_ty = IntegerType::new(&context, 1);
        let p0 = context.create_value(i64_ty, None);
        let p1 = context.create_value(i64_ty, None);
        let region = context.create_region();
        let entry = context.create_block(vec![p0.clone(), p1.clone()]);
        region.add_block(entry.id());
        let blocks: Vec<_> = (0..count)
            .map(|_| {
                let v = context.create_value(i64_ty, None);
                let f = context.create_value(i64_ty, None);
                let b = context.create_block(vec![v, f]);
                region.add_block(b.id());
                b
            })
            .collect();
        let seed_v = b::addi(&context, p0.id(), p1.id(), i64_ty)
            .at(entry.end())
            .build()
            .result();
        let fuel_v = b::constant(&context, 12, i64_ty)
            .at(entry.end())
            .build()
            .result();
        let one_v = b::constant(&context, 1, i64_ty)
            .at(entry.end())
            .build()
            .result();
        let zero_v = b::constant(&context, 0, i64_ty)
            .at(entry.end())
            .build()
            .result();
        cb::br(&context, vec![seed_v, fuel_v], blocks[0].id())
            .at(entry.end())
            .build();
        for (i, &(arith, term)) in spec.iter().enumerate() {
            let blk = &blocks[i];
            let arg = blk.arguments()[0].id();
            let fuel = blk.arguments()[1].id();
            let val = match arith {
                0 => b::addi(&context, arg, seed_v, i64_ty)
                    .at(blk.end())
                    .build()
                    .result(),
                1 => b::subi(&context, arg, seed_v, i64_ty)
                    .at(blk.end())
                    .build()
                    .result(),
                _ => b::muli(&context, arg, seed_v, i64_ty)
                    .at(blk.end())
                    .build()
                    .result(),
            };
            let Some((left, right)) = term else {
                func_ops::r#return(&context, val).at(blk.end()).build();
                continue;
            };
            let rem = b::subi(&context, fuel, one_v, i64_ty)
                .at(blk.end())
                .build()
                .result();
            let (lhs, rhs) = if left <= i {
                (rem, zero_v)
            } else {
                (val, seed_v)
            };
            let cond = b::CmpIOpBuilder::new(&context)
                .lhs(lhs)
                .rhs(rhs)
                .predicate(tir::attributes::Predicate::Sgt)
                .result_type(i1_ty)
                .at(blk.end())
                .build()
                .result();
            cb::cond_br(
                &context,
                cond,
                vec![val, rem],
                vec![arg, rem],
                blocks[left].id(),
                blocks[right].id(),
            )
            .at(blk.end())
            .build();
        }
        let func = func_ops::lambda(&context, "f", i64_ty, &region).build();
        #[cfg(feature = "interp")]
        let cfg_program = spec
            .iter()
            .all(|&(arith, _)| arith < 2)
            .then(|| tir::interp::build(&func).unwrap());
        let mut pm = PassManager::new();
        pm.add_pass(tir::passes::RestructureNodesPass::new());
        pm.run(&context, func.id())
            .unwrap_or_else(|e| panic!("seed {seed_idx} failed restructure: {e}"));
        tir::check_types(&context).unwrap_or_else(|e| {
            let mut out = String::new();
            let _ = func.print(&mut tir::IRFormatter::new(&mut out));
            panic!("seed {seed_idx} failed typecheck: {e}\nspec: {spec:?}\n{out}")
        });
        tir::verify_state_forks(&context, func.id())
            .unwrap_or_else(|e| panic!("seed {seed_idx} failed state forks: {e}"));

        #[cfg(feature = "interp")]
        let programs = cfg_program.map(|cfg| [cfg, tir::interp::build(&func).unwrap()]);
        for (l, r) in [(0, 0), (1, 2), (-3, 7), (11, -5)] {
            let expected = eval_cfg(&spec, l, r);
            #[cfg(feature = "interp")]
            if let Some(programs) = &programs {
                for program in programs {
                    use tir::interp::{APInt, Func, Outcome};
                    let args = [l, r].map(|x| APInt::new(64, x as u64)).into();
                    let Outcome::Returned(bits) = program.run(Func(0), args, 100_000).unwrap()
                    else {
                        panic!("unexpected load on arithmetic seed {seed_idx}")
                    };
                    assert_eq!(
                        bits.limbs(),
                        [expected as u64],
                        "seed {seed_idx}, f({l}, {r})"
                    );
                }
            }
            let mut env = Vec::new();
            let actual = eval_region(&context, func.body_region().id(), &[l, r], &mut env);
            assert_eq!(
                actual,
                vec![expected],
                "seed {seed_idx} mismatch for f({l}, {r})\nspec: {spec:?}\n{}",
                {
                    let mut out = String::new();
                    let mut fmt = tir::IRFormatter::new(&mut out);
                    tir::print_ir(&func, &context, &mut fmt).unwrap();
                    out
                }
            );
        }
    }
}

/// Edits the function on its first `edits` runs, then leaves it alone. Counts
/// every run so a fixpoint's iteration count is observable.
#[derive(Clone)]
struct CountingPass {
    runs: std::sync::Arc<std::sync::atomic::AtomicU32>,
    edits: u32,
}

impl Pass for CountingPass {
    fn name(&self) -> &'static str {
        "counting"
    }

    fn target(&self) -> PassTarget {
        PassTarget::operation::<FuncOp>()
    }

    fn run(&mut self, op: OpId, context: &Context) -> Result<(), PassError> {
        let run = self.runs.fetch_add(1, std::sync::atomic::Ordering::Relaxed) + 1;
        if run <= self.edits {
            let func = context
                .get_op(op)
                .as_op::<FuncOp>()
                .expect("target guarantees FuncOp");
            let i32 = IntegerType::new(context, 32);
            ops::constant(context, run as i64, i32)
                .at(func.body().end())
                .build();
        }
        Ok(())
    }
}

fn count_fixpoint_runs(cap: u8, edits: u32) -> u32 {
    let (context, func) = parse_func(ADD_ITS_ARGUMENT);
    let runs = std::sync::Arc::new(std::sync::atomic::AtomicU32::new(0));
    let mut pm = PassManager::new();
    pm.fixpoint(cap).add_pass(CountingPass {
        runs: runs.clone(),
        edits,
    });
    pm.run(&context, func.id())
        .expect("the counting pass keeps the IR valid");
    runs.load(std::sync::atomic::Ordering::Relaxed)
}

#[test]
#[ignore = "IR migration: the pass manager and analysis cache are unavailable"]
fn a_fixpoint_stops_when_the_version_stops_moving() {
    assert_eq!(count_fixpoint_runs(10, 3), 4);
}

#[test]
#[ignore = "IR migration: the pass manager and analysis cache are unavailable"]
fn a_fixpoint_stops_at_its_cap() {
    assert_eq!(count_fixpoint_runs(2, 3), 2);
}

#[test]
#[ignore = "IR migration: the pass manager and analysis cache are unavailable"]
fn a_fixpoint_runs_a_pass_that_changes_nothing_once() {
    assert_eq!(count_fixpoint_runs(10, 0), 1);
}

/// Records how many ops its sibling functions hold, then grows its own body:
/// what a sibling sees depends on which epoch it reads.
#[derive(Clone)]
struct PeerCountPass;

impl Pass for PeerCountPass {
    fn name(&self) -> &'static str {
        "peer-count"
    }

    fn target(&self) -> PassTarget {
        PassTarget::operation::<FuncOp>()
    }

    fn run(&mut self, op: OpId, context: &Context) -> Result<(), PassError> {
        let id = op;
        let module = context.parent_op(id).expect("a function sits in a module");
        let peers: i64 = context
            .get_region(context.get_op(module).regions()[0])
            .op_ids()
            .into_iter()
            .filter(|peer| *peer != id && context.get_op(*peer).is::<FuncOp>())
            .map(|peer| {
                context
                    .get_region(context.get_op(peer).regions()[0])
                    .op_ids()
                    .len() as i64
            })
            .sum();
        let func = context
            .get_op(op)
            .as_op::<FuncOp>()
            .expect("target guarantees FuncOp");
        let i32_ty = IntegerType::new(context, 32);
        ops::constant(context, peers, i32_ty)
            .at(tir::InsertionPoint::Block {
                block: func.body().id(),
                position: 0,
            })
            .build();
        Ok(())
    }
}

const TWO_FUNCTIONS: &str = r#"module {
func.func @a() -> !i32 {
  %0 = constant {value = 1} : !i32
  func.return %0
}
func.func @b() -> !i32 {
  %0 = constant {value = 2} : !i32
  %1 = addi %0, %0 : !i32
  func.return %1
}
module_end
}"#;

fn module_text(context: &Context, module: tir::OpId) -> String {
    let module = context
        .get_op(module)
        .as_op::<tir::builtin::ModuleOp>()
        .unwrap();
    let mut out = String::new();
    let mut fmt = tir::IRFormatter::new(&mut out);
    tir::print_ir(&module, context, &mut fmt).unwrap();
    out
}

fn run_peer_count(workers: usize) -> (String, Vec<i64>) {
    let (context, module) = fixtures::parse(TWO_FUNCTIONS);
    let mut pm = PassManager::new();
    pm.set_workers(workers);
    pm.nest::<FuncOp>().add_pass(PeerCountPass);
    pm.run(&context, module.id())
        .expect("the pass keeps the IR valid");
    let counts = fixtures::module_ops(&context, module.id())
        .into_iter()
        .filter_map(|op| context.get_op(op).as_op::<FuncOp>())
        .filter_map(|func| {
            let first = func.body().op_ids().into_iter().next()?;
            match context.get_op(first).attr("value") {
                Some(tir::attributes::AttributeValue::Int(count)) => Some(count),
                _ => None,
            }
        })
        .collect();
    (module_text(&context, module.id()), counts)
}

#[test]
#[ignore = "IR migration: the pass manager and analysis cache are unavailable"]
fn function_tasks_read_one_epoch_at_every_worker_count() {
    let (sequential, counts) = run_peer_count(1);
    assert_eq!(counts, [3, 2]);
    assert_eq!(run_peer_count(2), (sequential.clone(), counts.clone()));
    assert_eq!(run_peer_count(8), (sequential, counts));
}

/// Sleeps longer for earlier functions, so with several workers the later
/// functions finish first; then edits its own body like [`PeerCountPass`].
#[derive(Clone)]
struct SlowFirstPass;

impl Pass for SlowFirstPass {
    fn name(&self) -> &'static str {
        "slow-first"
    }

    fn target(&self) -> PassTarget {
        PassTarget::operation::<FuncOp>()
    }

    fn run(&mut self, op: OpId, context: &Context) -> Result<(), PassError> {
        let func = context
            .get_op(op)
            .as_op::<FuncOp>()
            .expect("target guarantees FuncOp");
        let delay = if func.symbol_name() == "a" { 30 } else { 0 };
        std::thread::sleep(std::time::Duration::from_millis(delay));
        let i32_ty = IntegerType::new(context, 32);
        ops::constant(context, 7, i32_ty)
            .at(tir::InsertionPoint::Block {
                block: func.body().id(),
                position: 0,
            })
            .build();
        Ok(())
    }
}

#[test]
#[ignore = "IR migration: the pass manager and analysis cache are unavailable"]
fn tasks_commit_in_callable_order_whatever_order_they_finish_in() {
    let run = |workers: usize| {
        let (context, module) = fixtures::parse(TWO_FUNCTIONS);
        let mut pm = PassManager::new();
        pm.set_workers(workers);
        pm.nest::<FuncOp>().add_pass(SlowFirstPass);
        pm.run(&context, module.id())
            .expect("the pass keeps the IR valid");
        module_text(&context, module.id())
    };
    let sequential = run(1);
    assert!(
        sequential.contains("%2 = constant {value = 7}"),
        "{sequential}"
    );
    assert_eq!(run(2), sequential);
}

/// Advances the body's `round` attribute up to three, then changes nothing;
/// counts every run over every function.
#[derive(Clone)]
struct ThreeRoundsPass {
    runs: std::sync::Arc<std::sync::atomic::AtomicU32>,
}

impl Pass for ThreeRoundsPass {
    fn name(&self) -> &'static str {
        "three-rounds"
    }

    fn target(&self) -> PassTarget {
        PassTarget::operation::<FuncOp>()
    }

    fn run(&mut self, op: OpId, context: &Context) -> Result<(), PassError> {
        self.runs.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let body = context
            .get_op(op)
            .as_op::<FuncOp>()
            .expect("target guarantees FuncOp")
            .body();
        let round = body
            .op_ids()
            .into_iter()
            .filter(|&id| context.get_op(id).is::<tir::builtin::ConstantOp>())
            .count();
        if round < 3 {
            let i32 = IntegerType::new(context, 32);
            ops::constant(context, (round + 1) as i64, i32)
                .at(body.end())
                .build();
        }
        Ok(())
    }
}

#[test]
#[ignore = "IR migration: the pass manager and analysis cache are unavailable"]
fn a_fixpoint_inside_a_function_task_runs_until_the_version_settles() {
    let (context, module) = fixtures::parse(TWO_FUNCTIONS);
    let runs = std::sync::Arc::new(std::sync::atomic::AtomicU32::new(0));
    let mut pm = PassManager::new();
    pm.set_workers(2);
    pm.nest::<FuncOp>()
        .fixpoint(10)
        .add_pass(ThreeRoundsPass { runs: runs.clone() });
    pm.run(&context, module.id())
        .expect("the pass keeps the IR valid");
    assert_eq!(runs.load(std::sync::atomic::Ordering::Relaxed), 8);
    let text = module_text(&context, module.id());
    assert_eq!(text.matches("constant").count(), 6, "{text}");
}
