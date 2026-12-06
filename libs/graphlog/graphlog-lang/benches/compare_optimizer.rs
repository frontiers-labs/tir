//! Three-way head-to-head benchmark replicating the exact 11-rule TIR instcombine suite
//! from `graphlog-core/benches/compare_egglog.rs`:
//! 1. `graphlog_unopt`: `graphlog_core::ops::egraph::saturate` (previous-thread baseline)
//! 2. `graphlog_opt_vm`: `graphlog_lang::optimize` -> `graphlog_core::vm::saturate_ruleset`
//! 3. `tir_egglog`: compiled TEGG v15 bytecode via `tir-cdsl`

use std::hint::black_box;
use std::sync::Arc;

use graphlog_core::ops::{egraph, scope, table as table_ops};
use graphlog_core::{
    Action, Atom, ConstVal, CtorDecl, CtorId, CtorSchema, ExternDecl, ExternId, Guard, MergeKind,
    Pattern, Program as GlProgram, Table, TableDecl, TableId, Term, Type, Variance, vm,
};
use graphlog_lang::lower::{RawAction, RawAtom, RawGuard, RawRule, RawRuleset, RawTerm};
use graphlog_lang::optimize::{OptStats, optimize_ruleset};
use tir_bench::{
    BatchSize, BenchmarkId, Criterion, TMAMetrics, Throughput, criterion_group, criterion_main,
};
use tir_egglog::{Database, Extractor, Program, Schedule, Signature, Value};

const SEED: u64 = 0x6772_6170_686c_6f67;

fn next_rng(state: &mut u64) -> u64 {
    *state ^= *state << 13;
    *state ^= *state >> 7;
    *state ^= *state << 17;
    *state
}

const TEGG_INSTCOMBINE_CDSL: &str = r#"
use std::core::*;

let prog: EgglogProgram = EgglogProgram::ProgramFull(
    List(
        SortDecl::BaseSort("i64"),
        SortDecl::BaseSort("String"),
        SortDecl::EqSort("Operand"),
    ),
    List(
        ExternDecl::Extern("is_pow2", List("i64"), "i64"),
        ExternDecl::Extern("ctz", List("i64"), "i64"),
    ),
    List(
        TableDecl::Constructor("Sym", List("String", "Operand")),
        TableDecl::Constructor("Const", List("i64", "Operand")),
        TableDecl::Constructor("Addi", List("Operand", "Operand", "i64", "Operand")),
        TableDecl::Constructor("Subi", List("Operand", "Operand", "Operand")),
        TableDecl::Constructor("Muli", List("Operand", "Operand", "Operand")),
        TableDecl::Constructor("Shli", List("Operand", "Operand", "Operand")),
        TableDecl::Constructor("Andi", List("Operand", "Operand", "Operand")),
        TableDecl::Constructor("Ori", List("Operand", "Operand", "Operand")),
        TableDecl::Constructor("Xori", List("Operand", "Operand", "Operand")),
        TableDecl::Relation("Defined", List("Operand")),
    ),
    List(
        Ruleset::Ruleset(
            "instcombine",
            List(
                Rule::Clause(
                    "add_zero_r",
                    List(
                        Fact::Row("Const", List(Atom::IntLit(0), Atom::Var("z"))),
                        Fact::Row("Addi", List(Atom::Var("x"), Atom::Var("z"), Atom::Var("f"), Atom::Var("out"))),
                    ),
                    List(Action::Union(Atom::Var("out"), Atom::Var("x"))),
                ),
                Rule::Clause(
                    "add_zero_l",
                    List(
                        Fact::Row("Const", List(Atom::IntLit(0), Atom::Var("z"))),
                        Fact::Row("Addi", List(Atom::Var("z"), Atom::Var("x"), Atom::Var("f"), Atom::Var("out"))),
                    ),
                    List(Action::Union(Atom::Var("out"), Atom::Var("x"))),
                ),
                Rule::Clause(
                    "sub_zero",
                    List(
                        Fact::Row("Const", List(Atom::IntLit(0), Atom::Var("z"))),
                        Fact::Row("Subi", List(Atom::Var("x"), Atom::Var("z"), Atom::Var("out"))),
                    ),
                    List(Action::Union(Atom::Var("out"), Atom::Var("x"))),
                ),
                Rule::Clause(
                    "mul_one_r",
                    List(
                        Fact::Row("Const", List(Atom::IntLit(1), Atom::Var("o"))),
                        Fact::Row("Muli", List(Atom::Var("x"), Atom::Var("o"), Atom::Var("out"))),
                    ),
                    List(Action::Union(Atom::Var("out"), Atom::Var("x"))),
                ),
                Rule::Clause(
                    "mul_one_l",
                    List(
                        Fact::Row("Const", List(Atom::IntLit(1), Atom::Var("o"))),
                        Fact::Row("Muli", List(Atom::Var("o"), Atom::Var("x"), Atom::Var("out"))),
                    ),
                    List(Action::Union(Atom::Var("out"), Atom::Var("x"))),
                ),
                Rule::Clause(
                    "and_self",
                    List(Fact::Row("Andi", List(Atom::Var("x"), Atom::Var("x"), Atom::Var("out")))),
                    List(Action::Union(Atom::Var("out"), Atom::Var("x"))),
                ),
                Rule::Clause(
                    "or_self",
                    List(Fact::Row("Ori", List(Atom::Var("x"), Atom::Var("x"), Atom::Var("out")))),
                    List(Action::Union(Atom::Var("out"), Atom::Var("x"))),
                ),
                Rule::Clause(
                    "const_defined",
                    List(Fact::Row("Const", List(Atom::Var("k"), Atom::Var("c")))),
                    List(Action::Insert("Defined", List(Atom::Var("c")))),
                ),
                Rule::Clause(
                    "xor_self",
                    List(
                        Fact::Row("Xori", List(Atom::Var("x"), Atom::Var("x"), Atom::Var("out"))),
                        Fact::Row("Defined", List(Atom::Var("x"))),
                        Fact::Row("Const", List(Atom::IntLit(0), Atom::Var("z"))),
                    ),
                    List(Action::Union(Atom::Var("out"), Atom::Var("z"))),
                ),
                Rule::Clause(
                    "mul_zero_r",
                    List(
                        Fact::Row("Const", List(Atom::IntLit(0), Atom::Var("z"))),
                        Fact::Row("Muli", List(Atom::Var("x"), Atom::Var("z"), Atom::Var("out"))),
                        Fact::Row("Defined", List(Atom::Var("x"))),
                    ),
                    List(Action::Union(Atom::Var("out"), Atom::Var("z"))),
                ),
                Rule::Clause(
                    "mul_zero_l",
                    List(
                        Fact::Row("Const", List(Atom::IntLit(0), Atom::Var("z"))),
                        Fact::Row("Muli", List(Atom::Var("z"), Atom::Var("x"), Atom::Var("out"))),
                        Fact::Row("Defined", List(Atom::Var("x"))),
                    ),
                    List(Action::Union(Atom::Var("out"), Atom::Var("z"))),
                ),
                Rule::Clause(
                    "undo_add_r",
                    List(
                        Fact::Row("Addi", List(Atom::Var("x"), Atom::Var("y"), Atom::IntLit(0), Atom::Var("s"))),
                        Fact::Row("Subi", List(Atom::Var("s"), Atom::Var("y"), Atom::Var("out"))),
                    ),
                    List(Action::Union(Atom::Var("out"), Atom::Var("x"))),
                ),
                Rule::Clause(
                    "undo_add_l",
                    List(
                        Fact::Row("Addi", List(Atom::Var("y"), Atom::Var("x"), Atom::IntLit(0), Atom::Var("s"))),
                        Fact::Row("Subi", List(Atom::Var("s"), Atom::Var("y"), Atom::Var("out"))),
                    ),
                    List(Action::Union(Atom::Var("out"), Atom::Var("x"))),
                ),
                Rule::Clause(
                    "mul_pow2_r",
                    List(
                        Fact::Row("Const", List(Atom::Var("k"), Atom::Var("c"))),
                        Fact::Row("Muli", List(Atom::Var("x"), Atom::Var("c"), Atom::Var("out"))),
                        Fact::Eq(Atom::Call("is_pow2", List(Atom::Var("k"))), Atom::IntLit(1)),
                    ),
                    List(
                        Action::Union(
                            Atom::Var("out"),
                            Atom::Call(
                                "Shli",
                                List(
                                    Atom::Var("x"),
                                    Atom::Call("Const", List(Atom::Call("ctz", List(Atom::Var("k"))))),
                                ),
                            ),
                        ),
                    ),
                ),
                Rule::Clause(
                    "mul_pow2_l",
                    List(
                        Fact::Row("Const", List(Atom::Var("k"), Atom::Var("c"))),
                        Fact::Row("Muli", List(Atom::Var("c"), Atom::Var("x"), Atom::Var("out"))),
                        Fact::Eq(Atom::Call("is_pow2", List(Atom::Var("k"))), Atom::IntLit(1)),
                    ),
                    List(
                        Action::Union(
                            Atom::Var("out"),
                            Atom::Call(
                                "Shli",
                                List(
                                    Atom::Var("x"),
                                    Atom::Call("Const", List(Atom::Call("ctz", List(Atom::Var("k"))))),
                                ),
                            ),
                        ),
                    ),
                ),
                Rule::Clause(
                    "fold_addi",
                    List(
                        Fact::Row("Const", List(Atom::Var("a"), Atom::Var("ca"))),
                        Fact::Row("Const", List(Atom::Var("b"), Atom::Var("cb"))),
                        Fact::Row("Addi", List(Atom::Var("ca"), Atom::Var("cb"), Atom::Var("f"), Atom::Var("out"))),
                    ),
                    List(
                        Action::Union(
                            Atom::Var("out"),
                            Atom::Call("Const", List(Atom::Call("+", List(Atom::Var("a"), Atom::Var("b"))))),
                        ),
                    ),
                ),
            ),
            false,
            false,
        ),
    ),
    Schedule::RunNamed("instcombine", 0),
);
"#;

#[derive(Clone, Copy)]
enum DagOp {
    Addi(usize, usize, i64),
    Subi(usize, usize),
    Muli(usize, usize),
    Andi(usize, usize),
    Ori(usize, usize),
    Xori(usize, usize),
    UndoAdd(usize, usize),
}

fn generate_dag(n_ops: usize) -> Vec<DagOp> {
    let mut rng = SEED ^ (n_ops as u64);
    let c0_idx = 16;
    let c1_idx = 17;
    let c2_idx = 18;
    let mut ops = Vec::with_capacity(n_ops);
    for pool_len in 16..(16 + n_ops) {
        let a = (next_rng(&mut rng) as usize) % pool_len;
        let b = (next_rng(&mut rng) as usize) % pool_len;
        let nsw = i64::from(next_rng(&mut rng).is_multiple_of(3));
        let op = match next_rng(&mut rng) % 12 {
            0 => DagOp::Addi(a, c0_idx, nsw),
            1 => {
                let c1 = 16 + ((next_rng(&mut rng) as usize) % 4);
                let c2 = 16 + ((next_rng(&mut rng) as usize) % 4);
                DagOp::Addi(c1, c2, nsw)
            }
            2 => {
                let p2 = 20 + ((next_rng(&mut rng) as usize) % 4);
                DagOp::Muli(a, p2)
            }
            3 => DagOp::Muli(a, c1_idx),
            4 => DagOp::UndoAdd(a, b),
            5 => DagOp::Andi(a, a),
            6 => DagOp::Ori(a, a),
            7 => {
                let v = if next_rng(&mut rng).is_multiple_of(2) {
                    c2_idx
                } else {
                    a
                };
                DagOp::Xori(v, v)
            }
            8 => DagOp::Addi(a, b, nsw),
            9 => DagOp::Subi(a, b),
            10 => DagOp::Muli(a, b),
            _ => DagOp::Andi(a, b),
        };
        ops.push(op);
    }
    ops
}

struct GraphlogFixture {
    table: Table,
    patterns: Vec<Pattern>,
    vm_prog: GlProgram,
    stats: OptStats,
    roots: Vec<u32>,
    arg0: u32,
    c0: u32,
    c1: u32,
}

fn build_graphlog(dag: &[DagOp]) -> GraphlogFixture {
    let mut b = Table::builder("Operand");
    let sym = b.add_ctor(CtorSchema::constructor("sym", vec![Type::String]).with_cost(1));
    let constant = b.add_ctor(CtorSchema::constructor("const", vec![Type::Int]).with_cost(1));
    let addi = b.add_ctor(
        CtorSchema::constructor("addi", vec![Type::Node, Type::Node, Type::Int])
            .with_commutative(0, 1)
            .with_cost(1),
    );
    let subi =
        b.add_ctor(CtorSchema::constructor("subi", vec![Type::Node, Type::Node]).with_cost(1));
    let muli = b.add_ctor(
        CtorSchema::constructor("muli", vec![Type::Node, Type::Node])
            .with_commutative(0, 1)
            .with_cost(1),
    );
    let shli =
        b.add_ctor(CtorSchema::constructor("shli", vec![Type::Node, Type::Node]).with_cost(1));
    let andi = b.add_ctor(
        CtorSchema::constructor("andi", vec![Type::Node, Type::Node])
            .with_commutative(0, 1)
            .with_cost(1),
    );
    let ori = b.add_ctor(
        CtorSchema::constructor("ori", vec![Type::Node, Type::Node])
            .with_commutative(0, 1)
            .with_cost(1),
    );
    let xori = b.add_ctor(
        CtorSchema::constructor("xori", vec![Type::Node, Type::Node])
            .with_commutative(0, 1)
            .with_cost(1),
    );
    let defined = b.add_ctor(CtorSchema::relation("defined", vec![Type::Node]));

    let is_pow2 = b.add_extern(Arc::new(|tbl, args| {
        let v = tbl.resolve_int(args[0])?;
        Some(u32::from(v > 1 && (v & (v - 1)) == 0))
    }));
    let ctz_id = b.add_extern(Arc::new(|tbl, args| {
        let v = tbl.resolve_int(args[0])?;
        tbl.lookup_int(v.trailing_zeros() as i64)
    }));
    let add_exec = b.add_extern(Arc::new(|tbl, args| {
        let a = tbl.resolve_int(args[0])?;
        let b_val = tbl.resolve_int(args[1])?;
        tbl.lookup_int(a.wrapping_add(b_val))
    }));

    let mut tbl = b.build();
    let mut const_ids = Vec::with_capacity(65);
    for v in 0..=64i64 {
        const_ids.push(tbl.intern_int(v));
    }
    let i0 = const_ids[0];
    let i1 = const_ids[1];

    let mut pool = Vec::with_capacity(24 + dag.len());
    for i in 0..16 {
        let s = tbl.intern_string(format!("arg{i}"));
        let (_, id) = table_ops::insert(&mut tbl, sym, &[s], None, &[]).expect("sym");
        pool.push(id);
    }
    for &v in &[0i64, 1, 2, 3, 4, 8, 16, 32] {
        let (_, cid) =
            table_ops::insert(&mut tbl, constant, &[const_ids[v as usize]], None, &[]).expect("c");
        pool.push(cid);
    }
    let arg0 = pool[0];
    let c0 = pool[16];
    let c1 = pool[17];

    let mut roots = Vec::with_capacity(16);
    for (idx, &op) in dag.iter().enumerate() {
        let (_, res) = match op {
            DagOp::Addi(a, b_idx, nsw) => table_ops::insert(
                &mut tbl,
                addi,
                &[pool[a], pool[b_idx], const_ids[nsw as usize]],
                None,
                &[],
            )
            .expect("addi"),
            DagOp::Subi(a, b_idx) => {
                table_ops::insert(&mut tbl, subi, &[pool[a], pool[b_idx]], None, &[]).expect("subi")
            }
            DagOp::Muli(a, b_idx) => {
                table_ops::insert(&mut tbl, muli, &[pool[a], pool[b_idx]], None, &[]).expect("muli")
            }
            DagOp::Andi(a, b_idx) => {
                table_ops::insert(&mut tbl, andi, &[pool[a], pool[b_idx]], None, &[]).expect("andi")
            }
            DagOp::Ori(a, b_idx) => {
                table_ops::insert(&mut tbl, ori, &[pool[a], pool[b_idx]], None, &[]).expect("ori")
            }
            DagOp::Xori(a, b_idx) => {
                table_ops::insert(&mut tbl, xori, &[pool[a], pool[b_idx]], None, &[]).expect("xori")
            }
            DagOp::UndoAdd(a, b_idx) => {
                let (_, sum) =
                    table_ops::insert(&mut tbl, addi, &[pool[a], pool[b_idx], i0], None, &[])
                        .expect("sum");
                table_ops::insert(&mut tbl, subi, &[sum, pool[b_idx]], None, &[]).expect("undo")
            }
        };
        pool.push(res);
        if idx + 16 >= dag.len() {
            roots.push(res);
        }
    }

    let patterns = vec![
        Pattern {
            name: "add_zero".into(),
            atoms: vec![
                Atom {
                    ctor: constant,
                    cols: vec![Term::Const(i0), Term::Var(1)],
                },
                Atom {
                    ctor: addi,
                    cols: vec![Term::Var(0), Term::Var(1), Term::Var(2), Term::Var(3)],
                },
            ],
            guards: vec![],
            actions: vec![Action::Union {
                lhs: Term::Var(3),
                rhs: Term::Var(0),
            }],
        },
        Pattern {
            name: "sub_zero".into(),
            atoms: vec![
                Atom {
                    ctor: constant,
                    cols: vec![Term::Const(i0), Term::Var(1)],
                },
                Atom {
                    ctor: subi,
                    cols: vec![Term::Var(0), Term::Var(1), Term::Var(2)],
                },
            ],
            guards: vec![],
            actions: vec![Action::Union {
                lhs: Term::Var(2),
                rhs: Term::Var(0),
            }],
        },
        Pattern {
            name: "mul_one".into(),
            atoms: vec![
                Atom {
                    ctor: constant,
                    cols: vec![Term::Const(i1), Term::Var(1)],
                },
                Atom {
                    ctor: muli,
                    cols: vec![Term::Var(0), Term::Var(1), Term::Var(2)],
                },
            ],
            guards: vec![],
            actions: vec![Action::Union {
                lhs: Term::Var(2),
                rhs: Term::Var(0),
            }],
        },
        Pattern {
            name: "and_self".into(),
            atoms: vec![Atom {
                ctor: andi,
                cols: vec![Term::Var(0), Term::Var(0), Term::Var(1)],
            }],
            guards: vec![],
            actions: vec![Action::Union {
                lhs: Term::Var(1),
                rhs: Term::Var(0),
            }],
        },
        Pattern {
            name: "or_self".into(),
            atoms: vec![Atom {
                ctor: ori,
                cols: vec![Term::Var(0), Term::Var(0), Term::Var(1)],
            }],
            guards: vec![],
            actions: vec![Action::Union {
                lhs: Term::Var(1),
                rhs: Term::Var(0),
            }],
        },
        Pattern {
            name: "const_defined".into(),
            atoms: vec![Atom {
                ctor: constant,
                cols: vec![Term::Var(0), Term::Var(1)],
            }],
            guards: vec![],
            actions: vec![Action::Insert {
                ctor: defined,
                keys: vec![Term::Var(1)],
                out: None,
                payload: vec![],
                bind_out: None,
            }],
        },
        Pattern {
            name: "xor_self".into(),
            atoms: vec![
                Atom {
                    ctor: xori,
                    cols: vec![Term::Var(0), Term::Var(0), Term::Var(1)],
                },
                Atom {
                    ctor: defined,
                    cols: vec![Term::Var(0)],
                },
                Atom {
                    ctor: constant,
                    cols: vec![Term::Const(i0), Term::Var(2)],
                },
            ],
            guards: vec![],
            actions: vec![Action::Union {
                lhs: Term::Var(1),
                rhs: Term::Var(2),
            }],
        },
        Pattern {
            name: "mul_zero".into(),
            atoms: vec![
                Atom {
                    ctor: constant,
                    cols: vec![Term::Const(i0), Term::Var(1)],
                },
                Atom {
                    ctor: muli,
                    cols: vec![Term::Var(0), Term::Var(1), Term::Var(2)],
                },
                Atom {
                    ctor: defined,
                    cols: vec![Term::Var(0)],
                },
            ],
            guards: vec![],
            actions: vec![Action::Union {
                lhs: Term::Var(2),
                rhs: Term::Var(1),
            }],
        },
        Pattern {
            name: "undo_add".into(),
            atoms: vec![
                Atom {
                    ctor: addi,
                    cols: vec![Term::Var(0), Term::Var(1), Term::Const(i0), Term::Var(2)],
                },
                Atom {
                    ctor: subi,
                    cols: vec![Term::Var(2), Term::Var(1), Term::Var(3)],
                },
            ],
            guards: vec![],
            actions: vec![Action::Union {
                lhs: Term::Var(3),
                rhs: Term::Var(0),
            }],
        },
        Pattern {
            name: "mul_pow2".into(),
            atoms: vec![
                Atom {
                    ctor: constant,
                    cols: vec![Term::Var(1), Term::Var(2)],
                },
                Atom {
                    ctor: muli,
                    cols: vec![Term::Var(0), Term::Var(2), Term::Var(3)],
                },
            ],
            guards: vec![Guard::ExternPred {
                func: is_pow2,
                args: vec![Term::Var(1)],
            }],
            actions: vec![
                Action::CallExtern {
                    func: ctz_id,
                    args: vec![Term::Var(1)],
                    bind: 10,
                },
                Action::Insert {
                    ctor: constant,
                    keys: vec![Term::Var(10)],
                    out: None,
                    payload: vec![],
                    bind_out: Some(11),
                },
                Action::Insert {
                    ctor: shli,
                    keys: vec![Term::Var(0), Term::Var(11)],
                    out: None,
                    payload: vec![],
                    bind_out: Some(12),
                },
                Action::Union {
                    lhs: Term::Var(3),
                    rhs: Term::Var(12),
                },
            ],
        },
        Pattern {
            name: "fold_addi".into(),
            atoms: vec![
                Atom {
                    ctor: constant,
                    cols: vec![Term::Var(0), Term::Var(1)],
                },
                Atom {
                    ctor: constant,
                    cols: vec![Term::Var(2), Term::Var(3)],
                },
                Atom {
                    ctor: addi,
                    cols: vec![Term::Var(1), Term::Var(3), Term::Var(4), Term::Var(5)],
                },
            ],
            guards: vec![],
            actions: vec![
                Action::CallExtern {
                    func: add_exec,
                    args: vec![Term::Var(0), Term::Var(2)],
                    bind: 10,
                },
                Action::Insert {
                    ctor: constant,
                    keys: vec![Term::Var(10)],
                    out: None,
                    payload: vec![],
                    bind_out: Some(11),
                },
                Action::Union {
                    lhs: Term::Var(5),
                    rhs: Term::Var(11),
                },
            ],
        },
    ];

    let (vm_prog, stats) = compile_optimized_instcombine(
        sym, constant, addi, subi, muli, shli, andi, ori, xori, defined, is_pow2, ctz_id, add_exec,
    );

    GraphlogFixture {
        table: tbl,
        patterns,
        vm_prog,
        stats,
        roots,
        arg0,
        c0,
        c1,
    }
}

#[expect(clippy::too_many_arguments)]
fn compile_optimized_instcombine(
    _sym: CtorId,
    constant: CtorId,
    addi: CtorId,
    subi: CtorId,
    muli: CtorId,
    shli: CtorId,
    andi: CtorId,
    ori: CtorId,
    xori: CtorId,
    defined: CtorId,
    is_pow2: ExternId,
    ctz_id: ExternId,
    add_exec: ExternId,
) -> (GlProgram, OptStats) {
    let table_decl = TableDecl {
        name: "Operand".into(),
        ctors: vec![
            CtorDecl {
                name: "sym".into(),
                key_types: vec![Type::String],
                key_variance: vec![Variance::Covariant],
                commutative: None,
                out_type: Some(Type::Node),
                payload_types: vec![],
                merge: MergeKind::Old,
                cost: 1,
            },
            CtorDecl {
                name: "const".into(),
                key_types: vec![Type::Int],
                key_variance: vec![Variance::Covariant],
                commutative: None,
                out_type: Some(Type::Node),
                payload_types: vec![],
                merge: MergeKind::Old,
                cost: 1,
            },
            CtorDecl {
                name: "addi".into(),
                key_types: vec![Type::Node, Type::Node, Type::Int],
                key_variance: vec![Variance::Covariant; 3],
                commutative: Some((0, 1)),
                out_type: Some(Type::Node),
                payload_types: vec![],
                merge: MergeKind::Old,
                cost: 1,
            },
            CtorDecl {
                name: "subi".into(),
                key_types: vec![Type::Node, Type::Node],
                key_variance: vec![Variance::Covariant; 2],
                commutative: None,
                out_type: Some(Type::Node),
                payload_types: vec![],
                merge: MergeKind::Old,
                cost: 1,
            },
            CtorDecl {
                name: "muli".into(),
                key_types: vec![Type::Node, Type::Node],
                key_variance: vec![Variance::Covariant; 2],
                commutative: Some((0, 1)),
                out_type: Some(Type::Node),
                payload_types: vec![],
                merge: MergeKind::Old,
                cost: 1,
            },
            CtorDecl {
                name: "shli".into(),
                key_types: vec![Type::Node, Type::Node],
                key_variance: vec![Variance::Covariant; 2],
                commutative: None,
                out_type: Some(Type::Node),
                payload_types: vec![],
                merge: MergeKind::Old,
                cost: 1,
            },
            CtorDecl {
                name: "andi".into(),
                key_types: vec![Type::Node, Type::Node],
                key_variance: vec![Variance::Covariant; 2],
                commutative: Some((0, 1)),
                out_type: Some(Type::Node),
                payload_types: vec![],
                merge: MergeKind::Old,
                cost: 1,
            },
            CtorDecl {
                name: "ori".into(),
                key_types: vec![Type::Node, Type::Node],
                key_variance: vec![Variance::Covariant; 2],
                commutative: Some((0, 1)),
                out_type: Some(Type::Node),
                payload_types: vec![],
                merge: MergeKind::Old,
                cost: 1,
            },
            CtorDecl {
                name: "xori".into(),
                key_types: vec![Type::Node, Type::Node],
                key_variance: vec![Variance::Covariant; 2],
                commutative: Some((0, 1)),
                out_type: Some(Type::Node),
                payload_types: vec![],
                merge: MergeKind::Old,
                cost: 1,
            },
            CtorDecl {
                name: "defined".into(),
                key_types: vec![Type::Node],
                key_variance: vec![Variance::Invariant],
                commutative: None,
                out_type: None,
                payload_types: vec![],
                merge: MergeKind::Old,
                cost: 1,
            },
        ],
        externs: vec![
            ExternDecl {
                name: "is_pow2".into(),
                arg_types: vec![Type::Int],
                ret_type: Type::Int,
            },
            ExternDecl {
                name: "ctz".into(),
                arg_types: vec![Type::Int],
                ret_type: Type::Int,
            },
            ExternDecl {
                name: "addi::exec".into(),
                arg_types: vec![Type::Int, Type::Int],
                ret_type: Type::Int,
            },
        ],
        smt_schema: Default::default(),
    };

    let c0 = RawTerm::Const(ConstVal::IntPool(0));
    let c1 = RawTerm::Const(ConstVal::IntPool(1));
    let raw_rs = RawRuleset {
        name: "instcombine".into(),
        table: TableId(0),
        rules: vec![
            RawRule {
                name: "add_zero".into(),
                atoms: vec![
                    RawAtom {
                        ctor: constant,
                        cols: vec![c0.clone(), RawTerm::Var(1)],
                    },
                    RawAtom {
                        ctor: addi,
                        cols: vec![
                            RawTerm::Var(0),
                            RawTerm::Var(1),
                            RawTerm::Var(2),
                            RawTerm::Var(3),
                        ],
                    },
                ],
                guards: vec![],
                actions: vec![RawAction::Union {
                    lhs: RawTerm::Var(3),
                    rhs: RawTerm::Var(0),
                }],
            },
            RawRule {
                name: "sub_zero".into(),
                atoms: vec![
                    RawAtom {
                        ctor: constant,
                        cols: vec![c0.clone(), RawTerm::Var(1)],
                    },
                    RawAtom {
                        ctor: subi,
                        cols: vec![RawTerm::Var(0), RawTerm::Var(1), RawTerm::Var(2)],
                    },
                ],
                guards: vec![],
                actions: vec![RawAction::Union {
                    lhs: RawTerm::Var(2),
                    rhs: RawTerm::Var(0),
                }],
            },
            RawRule {
                name: "mul_one".into(),
                atoms: vec![
                    RawAtom {
                        ctor: constant,
                        cols: vec![c1, RawTerm::Var(1)],
                    },
                    RawAtom {
                        ctor: muli,
                        cols: vec![RawTerm::Var(0), RawTerm::Var(1), RawTerm::Var(2)],
                    },
                ],
                guards: vec![],
                actions: vec![RawAction::Union {
                    lhs: RawTerm::Var(2),
                    rhs: RawTerm::Var(0),
                }],
            },
            RawRule {
                name: "and_self".into(),
                atoms: vec![RawAtom {
                    ctor: andi,
                    cols: vec![RawTerm::Var(0), RawTerm::Var(0), RawTerm::Var(1)],
                }],
                guards: vec![],
                actions: vec![RawAction::Union {
                    lhs: RawTerm::Var(1),
                    rhs: RawTerm::Var(0),
                }],
            },
            RawRule {
                name: "or_self".into(),
                atoms: vec![RawAtom {
                    ctor: ori,
                    cols: vec![RawTerm::Var(0), RawTerm::Var(0), RawTerm::Var(1)],
                }],
                guards: vec![],
                actions: vec![RawAction::Union {
                    lhs: RawTerm::Var(1),
                    rhs: RawTerm::Var(0),
                }],
            },
            RawRule {
                name: "const_defined".into(),
                atoms: vec![RawAtom {
                    ctor: constant,
                    cols: vec![RawTerm::Var(0), RawTerm::Var(1)],
                }],
                guards: vec![],
                actions: vec![RawAction::Insert {
                    ctor: defined,
                    keys: vec![RawTerm::Var(1)],
                    out: None,
                    payload: vec![],
                    bind_out: None,
                }],
            },
            RawRule {
                name: "xor_self".into(),
                atoms: vec![
                    RawAtom {
                        ctor: xori,
                        cols: vec![RawTerm::Var(0), RawTerm::Var(0), RawTerm::Var(1)],
                    },
                    RawAtom {
                        ctor: defined,
                        cols: vec![RawTerm::Var(0)],
                    },
                    RawAtom {
                        ctor: constant,
                        cols: vec![c0.clone(), RawTerm::Var(2)],
                    },
                ],
                guards: vec![],
                actions: vec![RawAction::Union {
                    lhs: RawTerm::Var(1),
                    rhs: RawTerm::Var(2),
                }],
            },
            RawRule {
                name: "mul_zero".into(),
                atoms: vec![
                    RawAtom {
                        ctor: constant,
                        cols: vec![c0.clone(), RawTerm::Var(1)],
                    },
                    RawAtom {
                        ctor: muli,
                        cols: vec![RawTerm::Var(0), RawTerm::Var(1), RawTerm::Var(2)],
                    },
                    RawAtom {
                        ctor: defined,
                        cols: vec![RawTerm::Var(0)],
                    },
                ],
                guards: vec![],
                actions: vec![RawAction::Union {
                    lhs: RawTerm::Var(2),
                    rhs: RawTerm::Var(1),
                }],
            },
            RawRule {
                name: "undo_add".into(),
                atoms: vec![
                    RawAtom {
                        ctor: addi,
                        cols: vec![RawTerm::Var(0), RawTerm::Var(1), c0, RawTerm::Var(2)],
                    },
                    RawAtom {
                        ctor: subi,
                        cols: vec![RawTerm::Var(2), RawTerm::Var(1), RawTerm::Var(3)],
                    },
                ],
                guards: vec![],
                actions: vec![RawAction::Union {
                    lhs: RawTerm::Var(3),
                    rhs: RawTerm::Var(0),
                }],
            },
            RawRule {
                name: "mul_pow2".into(),
                atoms: vec![
                    RawAtom {
                        ctor: constant,
                        cols: vec![RawTerm::Var(1), RawTerm::Var(2)],
                    },
                    RawAtom {
                        ctor: muli,
                        cols: vec![RawTerm::Var(0), RawTerm::Var(2), RawTerm::Var(3)],
                    },
                ],
                guards: vec![RawGuard::ExternPred {
                    func: is_pow2,
                    args: vec![RawTerm::Var(1)],
                }],
                actions: vec![
                    RawAction::CallExtern {
                        func: ctz_id,
                        args: vec![RawTerm::Var(1)],
                        bind: 10,
                    },
                    RawAction::Insert {
                        ctor: constant,
                        keys: vec![RawTerm::Var(10)],
                        out: None,
                        payload: vec![],
                        bind_out: Some(11),
                    },
                    RawAction::Insert {
                        ctor: shli,
                        keys: vec![RawTerm::Var(0), RawTerm::Var(11)],
                        out: None,
                        payload: vec![],
                        bind_out: Some(12),
                    },
                    RawAction::Union {
                        lhs: RawTerm::Var(3),
                        rhs: RawTerm::Var(12),
                    },
                ],
            },
            RawRule {
                name: "fold_addi".into(),
                atoms: vec![
                    RawAtom {
                        ctor: constant,
                        cols: vec![RawTerm::Var(0), RawTerm::Var(1)],
                    },
                    RawAtom {
                        ctor: constant,
                        cols: vec![RawTerm::Var(2), RawTerm::Var(3)],
                    },
                    RawAtom {
                        ctor: addi,
                        cols: vec![
                            RawTerm::Var(1),
                            RawTerm::Var(3),
                            RawTerm::Var(4),
                            RawTerm::Var(5),
                        ],
                    },
                ],
                guards: vec![],
                actions: vec![
                    RawAction::CallExtern {
                        func: add_exec,
                        args: vec![RawTerm::Var(0), RawTerm::Var(2)],
                        bind: 10,
                    },
                    RawAction::Insert {
                        ctor: constant,
                        keys: vec![RawTerm::Var(10)],
                        out: None,
                        payload: vec![],
                        bind_out: Some(11),
                    },
                    RawAction::Union {
                        lhs: RawTerm::Var(5),
                        rhs: RawTerm::Var(11),
                    },
                ],
            },
        ],
    };

    let mut stats = OptStats::default();
    let rs_plan = optimize_ruleset(&raw_rs, &table_decl, &mut stats).expect("optimize");
    let prog = GlProgram {
        ints: vec![0, 1],
        strings: vec![],
        tables: vec![table_decl],
        rulesets: vec![rs_plan],
        n_schedule_regs: 0,
        n_args: 0,
        schedule: vec![],
    };
    prog.validate().expect("valid bitcode");
    (prog, stats)
}

struct EgglogFixture {
    db: Database,
    program: Program,
    roots: Vec<Value>,
    arg0: Value,
    c0: Value,
    c1: Value,
}

fn compile_tegg_bytes() -> Vec<u8> {
    let mut checked = tir_cdsl::compile_source(TEGG_INSTCOMBINE_CDSL).expect("compile cdsl");
    checked.emit_tegg().expect("emit tegg")
}

fn build_tir_egglog(tegg_bytes: &[u8], dag: &[DagOp]) -> EgglogFixture {
    let mut db = Database::new();
    let i64_s = db.sort("i64").expect("i64");
    db.add_primitive(
        "is_pow2",
        Signature {
            inputs: vec![i64_s],
            output: i64_s,
        },
        |ctx, args| {
            let v = ctx.base_value::<i64>(args[0]);
            Some(ctx.base(i64::from(v > 1 && (v & (v - 1)) == 0)))
        },
    );
    db.add_primitive(
        "ctz",
        Signature {
            inputs: vec![i64_s],
            output: i64_s,
        },
        |ctx, args| {
            let v = ctx.base_value::<i64>(args[0]);
            Some(ctx.base(v.trailing_zeros() as i64))
        },
    );

    let program = Program::load(tegg_bytes, &mut db).expect("load tegg");
    let sym = db.table("Sym").expect("Sym");
    let constant = db.table("Const").expect("Const");
    let addi = db.table("Addi").expect("Addi");
    let subi = db.table("Subi").expect("Subi");
    let muli = db.table("Muli").expect("Muli");
    let andi = db.table("Andi").expect("Andi");
    let ori = db.table("Ori").expect("Ori");
    let xori = db.table("Xori").expect("Xori");

    let mut pool = Vec::with_capacity(24 + dag.len());
    for i in 0..16 {
        let s = db.base(format!("arg{i}"));
        pool.push(db.entry(sym, &[s]).expect("sym"));
    }
    for &v in &[0i64, 1, 2, 3, 4, 8, 16, 32] {
        let bv = db.base(v);
        pool.push(db.entry(constant, &[bv]).expect("const"));
    }
    let arg0 = pool[0];
    let c0 = pool[16];
    let c1 = pool[17];

    let v0 = db.base(0i64);
    let v1 = db.base(1i64);
    let mut roots = Vec::with_capacity(16);
    for (idx, &op) in dag.iter().enumerate() {
        let res = match op {
            DagOp::Addi(a, b_idx, nsw) => {
                let f = if nsw == 0 { v0 } else { v1 };
                db.entry(addi, &[pool[a], pool[b_idx], f]).expect("addi")
            }
            DagOp::Subi(a, b_idx) => db.entry(subi, &[pool[a], pool[b_idx]]).expect("subi"),
            DagOp::Muli(a, b_idx) => db.entry(muli, &[pool[a], pool[b_idx]]).expect("muli"),
            DagOp::Andi(a, b_idx) => db.entry(andi, &[pool[a], pool[b_idx]]).expect("andi"),
            DagOp::Ori(a, b_idx) => db.entry(ori, &[pool[a], pool[b_idx]]).expect("ori"),
            DagOp::Xori(a, b_idx) => db.entry(xori, &[pool[a], pool[b_idx]]).expect("xori"),
            DagOp::UndoAdd(a, b_idx) => {
                let sum = db.entry(addi, &[pool[a], pool[b_idx], v0]).expect("sum");
                db.entry(subi, &[sum, pool[b_idx]]).expect("undo")
            }
        };
        pool.push(res);
        if idx + 16 >= dag.len() {
            roots.push(res);
        }
    }

    EgglogFixture {
        db,
        program,
        roots,
        arg0,
        c0,
        c1,
    }
}

fn verify_three_way_parity(tegg_bytes: &[u8], dag: &[DagOp]) {
    let mut gl_unopt = build_graphlog(dag);
    let mut gl_opt_tbl = gl_unopt.table.clone();
    let mut eg = build_tir_egglog(tegg_bytes, dag);

    let rep_unopt = egraph::saturate(&mut gl_unopt.table, &gl_unopt.patterns, 16).expect("unopt");
    let rep_opt = vm::saturate_ruleset(
        &mut gl_opt_tbl,
        &gl_unopt.vm_prog,
        &gl_unopt.vm_prog.rulesets[0],
        16,
    )
    .expect("opt vm");
    assert!(rep_unopt.saturated);
    assert!(rep_opt.saturated);
    eg.program
        .run(
            &mut eg.db,
            &Schedule::saturate(Schedule::run("instcombine")),
            &[],
        )
        .expect("eg sat");

    for i in 0..gl_unopt.roots.len() {
        for j in (i + 1)..gl_unopt.roots.len() {
            let eq_unopt = table_ops::find(&gl_unopt.table, gl_unopt.roots[i])
                == table_ops::find(&gl_unopt.table, gl_unopt.roots[j]);
            let eq_opt = table_ops::find(&gl_opt_tbl, gl_unopt.roots[i])
                == table_ops::find(&gl_opt_tbl, gl_unopt.roots[j]);
            let eq_eg = eg.db.find(eg.roots[i]) == eg.db.find(eg.roots[j]);
            assert_eq!(eq_unopt, eq_opt, "unopt vs opt mismatch on ({i}, {j})");
            assert_eq!(eq_opt, eq_eg, "opt vs egglog mismatch on ({i}, {j})");
        }
    }
}

fn bench_compare_optimizer(c: &mut Criterion, _tma: &TMAMetrics) {
    let tegg_bytes = compile_tegg_bytes();
    let sched = Schedule::saturate(Schedule::run("instcombine"));

    let mut group = c.benchmark_group("compare_optimizer");
    let mut printed_stats = false;
    for &n_ops in &[100usize, 1000, 4000] {
        let dag = generate_dag(n_ops);
        verify_three_way_parity(&tegg_bytes, &dag);
        group.throughput(Throughput::Elements(n_ops as u64));

        let gl_base = build_graphlog(&dag);
        let eg_base = build_tir_egglog(&tegg_bytes, &dag);
        if !printed_stats {
            eprintln!(
                "Oatlog optimizer stats on 11-rule instcombine: {:?}",
                gl_base.stats
            );
            eprintln!(
                "  full_plan: {} nodes, {} required tries; {} delta plans",
                gl_base.vm_prog.rulesets[0].full_plan.nodes.len(),
                gl_base.vm_prog.rulesets[0].full_plan.required_tries.len(),
                gl_base.vm_prog.rulesets[0].delta_plans.len(),
            );
            printed_stats = true;
        }

        group.bench_with_input(
            BenchmarkId::new("saturate/graphlog_unopt", n_ops),
            &n_ops,
            |b, _| {
                b.iter_batched(
                    || gl_base.table.clone(),
                    |mut tbl| {
                        let rep = egraph::saturate(&mut tbl, &gl_base.patterns, 16).expect("sat");
                        black_box(rep.iterations)
                    },
                    BatchSize::LargeInput,
                );
            },
        );
        group.bench_with_input(
            BenchmarkId::new("saturate/graphlog_opt_vm", n_ops),
            &n_ops,
            |b, _| {
                b.iter_batched(
                    || gl_base.table.clone(),
                    |mut tbl| {
                        let rep = vm::saturate_ruleset(
                            &mut tbl,
                            &gl_base.vm_prog,
                            &gl_base.vm_prog.rulesets[0],
                            16,
                        )
                        .expect("vm sat");
                        black_box(rep.iterations)
                    },
                    BatchSize::LargeInput,
                );
            },
        );
        group.bench_with_input(
            BenchmarkId::new("saturate/tir_egglog", n_ops),
            &n_ops,
            |b, _| {
                b.iter_batched(
                    || (eg_base.db.clone(), eg_base.program.clone()),
                    |(mut db, mut prog)| black_box(prog.run(&mut db, &sched, &[]).expect("sat")),
                    BatchSize::LargeInput,
                );
            },
        );
    }
    group.finish();

    // Speculative scopes: 16 arms over 500-op saturated base table
    let dag500 = generate_dag(500);
    let mut gl = build_graphlog(&dag500);
    egraph::saturate(&mut gl.table, &gl.patterns, 16).expect("gl base");
    let mut gl_vm = build_graphlog(&dag500);
    vm::saturate_ruleset(
        &mut gl_vm.table,
        &gl_vm.vm_prog,
        &gl_vm.vm_prog.rulesets[0],
        16,
    )
    .expect("gl_vm base");
    let mut eg = build_tir_egglog(&tegg_bytes, &dag500);
    eg.program.run(&mut eg.db, &sched, &[]).expect("eg base");

    let mut sgroup = c.benchmark_group("compare_optimizer_scopes");
    sgroup.throughput(Throughput::Elements(16));

    sgroup.bench_function("branch_arms_16_over_500/graphlog_unopt", |b| {
        b.iter(|| {
            let mut sum = 0u64;
            for arm_idx in 0..16 {
                let assume = if arm_idx % 2 == 0 { gl.c0 } else { gl.c1 };
                let ext = scope::with_scope(&gl.table, |arm| {
                    scope::assume_eq(arm, gl.arg0, assume);
                    egraph::saturate(arm, &gl.patterns, 8)?;
                    egraph::extract(arm, gl.roots[0])
                })
                .expect("arm");
                sum += u64::from(ext.cost);
            }
            black_box(sum)
        });
    });

    sgroup.bench_function("branch_arms_16_over_500/graphlog_opt_vm", |b| {
        b.iter(|| {
            let mut sum = 0u64;
            for arm_idx in 0..16 {
                let assume = if arm_idx % 2 == 0 { gl_vm.c0 } else { gl_vm.c1 };
                let ext = scope::with_scope(&gl_vm.table, |arm| {
                    scope::assume_eq(arm, gl_vm.arg0, assume);
                    vm::saturate_ruleset(arm, &gl_vm.vm_prog, &gl_vm.vm_prog.rulesets[0], 8)?;
                    egraph::extract(arm, gl_vm.roots[0])
                })
                .expect("arm");
                sum += u64::from(ext.cost);
            }
            black_box(sum)
        });
    });

    sgroup.bench_function("branch_arms_16_over_500/tir_egglog", |b| {
        b.iter(|| {
            let mut sum = 0usize;
            for arm_idx in 0..16 {
                let assume = if arm_idx % 2 == 0 { eg.c0 } else { eg.c1 };
                let color = eg.db.color();
                eg.db.union_in(color, eg.arg0, assume);
                eg.program
                    .saturate_in(&mut eg.db, color, "instcombine")
                    .expect("arm sat");
                let ext = Extractor::new_in(&eg.db, color);
                let (_td, root_id) = ext.best(eg.roots[0]).expect("best");
                sum = sum.wrapping_add(root_id);
                eg.db.drop_color(color);
            }
            black_box(sum)
        });
    });

    sgroup.finish();
}

criterion_group!(benches, bench_compare_optimizer);
criterion_main!(benches);
