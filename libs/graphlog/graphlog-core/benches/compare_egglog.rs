use std::hint::black_box;
use std::sync::Arc;

use graphlog_core::ops::{egraph, scope, table as table_ops};
use graphlog_core::{Action, Atom, CtorId, CtorSchema, Guard, Pattern, Table, Term, Type};
use tir_bench::{
    BatchSize, BenchmarkId, Criterion, TMAMetrics, Throughput, criterion_group, criterion_main,
};
use tir_egglog::{Database, Extractor, Program, Schedule, Signature, SortKind, Value};

const SEED: u64 = 0x6772_6170_686c_6f67;

fn next_rng(state: &mut u64) -> u64 {
    *state ^= *state << 13;
    *state ^= *state >> 7;
    *state ^= *state << 17;
    *state
}

// Identical instcombine ruleset compiled to TEGG bytecode via `tir-cdsl` for `tir-egglog`.
// Includes symmetric variants for commutative ops (`Addi`, `Muli`) matching `graphlog-core`'s
// `compile_pattern_variants` expansion.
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
                // 1a/1b. addi(x, 0, nsw) => x  (both orders)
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
                // 2. subi(x, 0) => x
                Rule::Clause(
                    "sub_zero",
                    List(
                        Fact::Row("Const", List(Atom::IntLit(0), Atom::Var("z"))),
                        Fact::Row("Subi", List(Atom::Var("x"), Atom::Var("z"), Atom::Var("out"))),
                    ),
                    List(Action::Union(Atom::Var("out"), Atom::Var("x"))),
                ),
                // 3a/3b. muli(x, 1) => x (both orders)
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
                // 4. andi(x, x) => x
                Rule::Clause(
                    "and_self",
                    List(Fact::Row("Andi", List(Atom::Var("x"), Atom::Var("x"), Atom::Var("out")))),
                    List(Action::Union(Atom::Var("out"), Atom::Var("x"))),
                ),
                // 5. ori(x, x) => x
                Rule::Clause(
                    "or_self",
                    List(Fact::Row("Ori", List(Atom::Var("x"), Atom::Var("x"), Atom::Var("out")))),
                    List(Action::Union(Atom::Var("out"), Atom::Var("x"))),
                ),
                // 6. const(k) => Defined(const(k))
                Rule::Clause(
                    "const_defined",
                    List(Fact::Row("Const", List(Atom::Var("k"), Atom::Var("c")))),
                    List(Action::Insert("Defined", List(Atom::Var("c")))),
                ),
                // 7. xori(x, x), Defined(x) => const(0)
                Rule::Clause(
                    "xor_self",
                    List(
                        Fact::Row("Xori", List(Atom::Var("x"), Atom::Var("x"), Atom::Var("out"))),
                        Fact::Row("Defined", List(Atom::Var("x"))),
                        Fact::Row("Const", List(Atom::IntLit(0), Atom::Var("z"))),
                    ),
                    List(Action::Union(Atom::Var("out"), Atom::Var("z"))),
                ),
                // 8a/8b. muli(x, 0), Defined(x) => const(0)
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
                // 9a/9b. subi(addi(x, y, 0), y) => x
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
                // 10a/10b. muli(x, pow2) => shli(x, const(ctz(pow2)))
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
                // 11. fold_addi: addi(const(a), const(b), f) => const(a + b)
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

// Pre-generate the exact IR DAG sequence once so both engines ingest identical operations.
fn generate_dag(n_ops: usize) -> Vec<DagOp> {
    let mut rng = SEED ^ (n_ops as u64);
    let c0_idx = 16;
    let c1_idx = 17;
    let c2_idx = 18;
    // Indices 16..24 are constants [0, 1, 2, 3, 4, 8, 16, 32]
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

    GraphlogFixture {
        table: tbl,
        patterns,
        roots,
        arg0,
        c0,
        c1,
    }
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
    let (roots, arg0, c0, c1) = populate_tir_egglog(&mut db, dag);
    EgglogFixture {
        db,
        program,
        roots,
        arg0,
        c0,
        c1,
    }
}

fn populate_tir_egglog(db: &mut Database, dag: &[DagOp]) -> (Vec<Value>, Value, Value, Value) {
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
    (roots, arg0, c0, c1)
}

fn verify_parity(tegg_bytes: &[u8], dag: &[DagOp]) {
    let mut gl = build_graphlog(dag);
    let mut eg = build_tir_egglog(tegg_bytes, dag);

    let rep = egraph::saturate(&mut gl.table, &gl.patterns, 16).expect("gl sat");
    assert!(rep.saturated);
    eg.program
        .run(
            &mut eg.db,
            &Schedule::saturate(Schedule::run("instcombine")),
            &[],
        )
        .expect("eg sat");

    // Verify pairwise equivalence of all 16 roots agrees 100% between both engines.
    for i in 0..gl.roots.len() {
        for j in (i + 1)..gl.roots.len() {
            let gl_eq =
                table_ops::find(&gl.table, gl.roots[i]) == table_ops::find(&gl.table, gl.roots[j]);
            let eg_eq = eg.db.find(eg.roots[i]) == eg.db.find(eg.roots[j]);
            assert_eq!(gl_eq, eg_eq, "equivalence mismatch on roots ({i}, {j})");
        }
    }
}

fn bench_compare_instcombine(c: &mut Criterion, _tma: &TMAMetrics) {
    let tegg_bytes = compile_tegg_bytes();
    let sched = Schedule::saturate(Schedule::run("instcombine"));

    let mut group = c.benchmark_group("compare_instcombine");
    for &n_ops in &[100usize, 1000, 4000] {
        let dag = generate_dag(n_ops);
        verify_parity(&tegg_bytes, &dag);
        group.throughput(Throughput::Elements(n_ops as u64));

        // 1. Seed (DAG insertion into a fresh schema-ready table/database)
        let mut empty_eg = Database::new();
        let i64_s = empty_eg.sort("i64").expect("i64");
        empty_eg.add_primitive(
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
        empty_eg.add_primitive(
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
        let _ = Program::load(&tegg_bytes, &mut empty_eg).expect("load schema");

        group.bench_with_input(BenchmarkId::new("seed/graphlog", n_ops), &n_ops, |b, _| {
            b.iter(|| black_box(build_graphlog(&dag).roots.len()));
        });
        group.bench_with_input(
            BenchmarkId::new("seed/tir_egglog", n_ops),
            &n_ops,
            |b, _| {
                b.iter_batched(
                    || empty_eg.clone(),
                    |mut db| black_box(populate_tir_egglog(&mut db, &dag).0.len()),
                    BatchSize::SmallInput,
                );
            },
        );

        // 2. Saturate
        let gl_base = build_graphlog(&dag);
        let eg_base = build_tir_egglog(&tegg_bytes, &dag);

        group.bench_with_input(
            BenchmarkId::new("saturate/graphlog", n_ops),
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

        // 3. Extract 16 roots from already-saturated e-graph
        let mut gl_sat = build_graphlog(&dag);
        egraph::saturate(&mut gl_sat.table, &gl_sat.patterns, 16).expect("gl sat");
        let mut eg_sat = build_tir_egglog(&tegg_bytes, &dag);
        eg_sat
            .program
            .run(&mut eg_sat.db, &sched, &[])
            .expect("eg sat");

        group.bench_with_input(
            BenchmarkId::new("extract_16/graphlog", n_ops),
            &n_ops,
            |b, _| {
                b.iter(|| {
                    let terms =
                        egraph::extract_many(&mut gl_sat.table, &gl_sat.roots).expect("ext");
                    let sum: u64 = terms.iter().map(|t| u64::from(t.cost)).sum();
                    black_box(sum)
                });
            },
        );
        group.bench_with_input(
            BenchmarkId::new("extract_16/tir_egglog", n_ops),
            &n_ops,
            |b, _| {
                b.iter(|| {
                    let ext = Extractor::new(&eg_sat.db);
                    let mut total = 0usize;
                    for &r in &eg_sat.roots {
                        let (_dag, root_id) = ext.best(r).expect("best");
                        total = total.wrapping_add(root_id);
                    }
                    black_box(total)
                });
            },
        );
    }
    group.finish();
}

fn bench_compare_scopes_and_rebuild(c: &mut Criterion, _tma: &TMAMetrics) {
    let tegg_bytes = compile_tegg_bytes();
    let sched = Schedule::saturate(Schedule::run("instcombine"));

    // 1. 16 speculative branch arms over a 500-op saturated base table
    let dag500 = generate_dag(500);
    let mut gl = build_graphlog(&dag500);
    egraph::saturate(&mut gl.table, &gl.patterns, 16).expect("gl base");
    let mut eg = build_tir_egglog(&tegg_bytes, &dag500);
    eg.program.run(&mut eg.db, &sched, &[]).expect("eg base");

    let mut group = c.benchmark_group("compare_scopes");
    group.throughput(Throughput::Elements(16));

    group.bench_function("branch_arms_16_over_500/graphlog", |b| {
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

    group.bench_function("branch_arms_16_over_500/tir_egglog", |b| {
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
    group.finish();

    // 2. Large rebuild: 131,072 Addi rows + 4,096 random unions
    const N_ROWS: usize = 131_072;
    let mut rng = SEED ^ 0x1234;
    let mut pairs = Vec::with_capacity(N_ROWS);
    for _ in 0..N_ROWS {
        let a = (next_rng(&mut rng) as usize) % N_ROWS;
        let b_idx = (next_rng(&mut rng) as usize) % N_ROWS;
        pairs.push((a, b_idx));
    }
    let mut merges = Vec::with_capacity(4096);
    for _ in 0..4096 {
        let a = (next_rng(&mut rng) as usize) % N_ROWS;
        let b_idx = (next_rng(&mut rng) as usize) % N_ROWS;
        merges.push((a, b_idx));
    }

    let mut gl_b = Table::builder("BigRebuild");
    let gl_add: CtorId =
        gl_b.add_ctor(CtorSchema::constructor("add", vec![Type::Node, Type::Node]).with_cost(1));
    let mut gl_tbl = gl_b.build();
    let gl_nodes: Vec<u32> = (0..N_ROWS)
        .map(|_| table_ops::make_node(&mut gl_tbl))
        .collect();
    for &(a, b_idx) in &pairs {
        table_ops::insert(
            &mut gl_tbl,
            gl_add,
            &[gl_nodes[a], gl_nodes[b_idx]],
            None,
            &[],
        )
        .expect("ins");
    }

    let mut eg_db = Database::new();
    let eg_sort = eg_db.add_sort("N", SortKind::Eq);
    let eg_add = eg_db.add_constructor("Add", &[eg_sort, eg_sort], eg_sort);
    let eg_nodes: Vec<Value> = (0..N_ROWS).map(|_| eg_db.fresh(eg_sort)).collect();
    for &(a, b_idx) in &pairs {
        eg_db
            .entry(eg_add, &[eg_nodes[a], eg_nodes[b_idx]])
            .expect("ins");
    }
    eg_db.rebuild().expect("init rebuild");

    let mut rgroup = c.benchmark_group("compare_rebuild");
    rgroup.throughput(Throughput::Elements(N_ROWS as u64));

    rgroup.bench_function("131072_rows_4k_unions/graphlog", |b| {
        b.iter_batched(
            || {
                let mut t = gl_tbl.clone();
                for &(a, b_idx) in &merges {
                    table_ops::union(&mut t, gl_nodes[a], gl_nodes[b_idx]);
                }
                t
            },
            |mut t| black_box(table_ops::rebuild(&mut t).expect("rebuild")),
            BatchSize::LargeInput,
        );
    });

    rgroup.bench_function("131072_rows_4k_unions/tir_egglog", |b| {
        b.iter_batched(
            || {
                let mut d = eg_db.clone();
                for &(a, b_idx) in &merges {
                    d.union(eg_nodes[a], eg_nodes[b_idx]);
                }
                d
            },
            |mut d| {
                d.rebuild().expect("rebuild");
                black_box(d.row_count(eg_add))
            },
            BatchSize::LargeInput,
        );
    });

    rgroup.finish();
}

criterion_group!(
    benches,
    bench_compare_instcombine,
    bench_compare_scopes_and_rebuild
);
criterion_main!(benches);
