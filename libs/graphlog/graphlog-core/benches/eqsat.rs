use std::hint::black_box;
use std::sync::Arc;
use std::time::Instant;

use graphlog_core::ops::{egraph, join, scope, table as table_ops};
use graphlog_core::{
    Action, Atom, CtorId, CtorSchema, Guard, MergePolicy, Pattern, Table, Term, Type, UnionFind,
};
use tir_bench::{
    BatchSize, BenchmarkId, Criterion, TMAMetrics, Throughput, criterion_group, criterion_main,
};

const SEED: u64 = 0x6772_6170_686c_6f67;

fn next_rng(state: &mut u64) -> u64 {
    *state ^= *state << 13;
    *state ^= *state >> 7;
    *state ^= *state << 17;
    *state
}

struct InstcombineFixture {
    table: Table,
    patterns: Vec<Pattern>,
    roots: Vec<u32>,
    sym: CtorId,
    constant: CtorId,
    addi: CtorId,
    i0: u32,
    i1: u32,
    no_nsw: u32,
    default_loc: u32,
}

fn build_instcombine(n_ops: usize) -> InstcombineFixture {
    let mut b = Table::builder("Operand");
    let sym = b.add_ctor(CtorSchema::constructor("sym", vec![Type::String]).with_cost(1));
    let constant =
        b.add_ctor(CtorSchema::constructor("builtin.constant", vec![Type::Int]).with_cost(1));
    let addi = b.add_ctor(
        CtorSchema::constructor(
            "builtin.addi",
            vec![Type::Node, Type::Node, Type::ScalarOption],
        )
        .with_commutative(0, 1)
        .with_payload(vec![Type::String])
        .with_merge(MergePolicy::Old)
        .with_cost(1),
    );
    let subi = b.add_ctor(
        CtorSchema::constructor("builtin.subi", vec![Type::Node, Type::Node]).with_cost(1),
    );
    let muli = b.add_ctor(
        CtorSchema::constructor("builtin.muli", vec![Type::Node, Type::Node])
            .with_commutative(0, 1)
            .with_cost(4),
    );
    let shli = b.add_ctor(
        CtorSchema::constructor("builtin.shli", vec![Type::Node, Type::Node]).with_cost(1),
    );
    let andi = b.add_ctor(
        CtorSchema::constructor("builtin.andi", vec![Type::Node, Type::Node])
            .with_commutative(0, 1)
            .with_cost(1),
    );
    let ori = b.add_ctor(
        CtorSchema::constructor("builtin.ori", vec![Type::Node, Type::Node])
            .with_commutative(0, 1)
            .with_cost(1),
    );
    let xori = b.add_ctor(
        CtorSchema::constructor("builtin.xori", vec![Type::Node, Type::Node])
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

    // Intern common integer constants used by folding and strength-reduction rules.
    let mut const_ids = Vec::with_capacity(65);
    for v in 0..=64i64 {
        const_ids.push(tbl.intern_int(v));
    }
    let i0 = const_ids[0];
    let i1 = const_ids[1];
    let no_nsw = tbl.intern_scalar_option(None);
    let yes_nsw = tbl.intern_scalar_option(Some(1));
    let default_loc = tbl.intern_string("loc:0");

    // Seed function arguments (16 live SSA inputs) and constants.
    let mut pool = Vec::with_capacity(n_ops + 32);
    let mut const_nodes = Vec::with_capacity(16);
    for i in 0..16 {
        let s = tbl.intern_string(format!("arg{i}"));
        let (_, id) = table_ops::insert(&mut tbl, sym, &[s], None, &[]).expect("sym");
        pool.push(id);
    }
    for &v in &[0i64, 1, 2, 3, 4, 8, 16, 32] {
        let iv = const_ids[v as usize];
        let (_, cid) = table_ops::insert(&mut tbl, constant, &[iv], None, &[]).expect("const");
        const_nodes.push(cid);
    }

    // Build a realistic DAG of `n_ops` IR operations with shared subexpressions and
    // ~45% simplifiable patterns (identities, pow2 muls, cancellations, constant folds).
    let mut rng = SEED ^ (n_ops as u64);
    let mut roots = Vec::new();
    for i in 0..n_ops {
        let a = pool[(next_rng(&mut rng) as usize) % pool.len()];
        let b_val = pool[(next_rng(&mut rng) as usize) % pool.len()];
        let nsw = if next_rng(&mut rng).is_multiple_of(3) {
            yes_nsw
        } else {
            no_nsw
        };
        let loc = if i.is_multiple_of(4) {
            tbl.intern_string(format!("loc:{i}"))
        } else {
            default_loc
        };

        let (_, res) = match next_rng(&mut rng) % 12 {
            // addi(a, 0)
            0 => table_ops::insert(&mut tbl, addi, &[a, const_nodes[0], nsw], None, &[loc])
                .expect("add0"),
            // addi(const, const)
            1 => {
                let c1 = const_nodes[(next_rng(&mut rng) as usize) % 4];
                let c2 = const_nodes[(next_rng(&mut rng) as usize) % 4];
                table_ops::insert(&mut tbl, addi, &[c1, c2, nsw], None, &[loc]).expect("addcc")
            }
            // muli(a, pow2)
            2 => {
                let p2 = const_nodes[4 + ((next_rng(&mut rng) as usize) % 4)];
                table_ops::insert(&mut tbl, muli, &[a, p2], None, &[]).expect("mulp2")
            }
            // muli(a, 1)
            3 => table_ops::insert(&mut tbl, muli, &[a, const_nodes[1]], None, &[]).expect("mul1"),
            // subi(addi(a, b), b)
            4 => {
                let (_, sum) = table_ops::insert(&mut tbl, addi, &[a, b_val, no_nsw], None, &[loc])
                    .expect("sum");
                table_ops::insert(&mut tbl, subi, &[sum, b_val], None, &[]).expect("undo")
            }
            // andi(a, a) / ori(a, a)
            5 => table_ops::insert(&mut tbl, andi, &[a, a], None, &[]).expect("and_self"),
            6 => table_ops::insert(&mut tbl, ori, &[a, a], None, &[]).expect("or_self"),
            // xori(a, a) on defined constant or general value
            7 => {
                let v = if next_rng(&mut rng).is_multiple_of(2) {
                    const_nodes[2]
                } else {
                    a
                };
                table_ops::insert(&mut tbl, xori, &[v, v], None, &[]).expect("xor_self")
            }
            // General non-trivial arithmetic / bitwise ops
            8 => table_ops::insert(&mut tbl, addi, &[a, b_val, nsw], None, &[loc]).expect("add"),
            9 => table_ops::insert(&mut tbl, subi, &[a, b_val], None, &[]).expect("sub"),
            10 => table_ops::insert(&mut tbl, muli, &[a, b_val], None, &[]).expect("mul"),
            _ => table_ops::insert(&mut tbl, andi, &[a, b_val], None, &[]).expect("and"),
        };
        pool.push(res);
        if i + 16 >= n_ops {
            roots.push(res);
        }
    }

    let patterns = vec![
        // 1. addi(x, 0, nsw) => x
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
        // 2. subi(x, 0) => x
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
        // 3. muli(x, 1) => x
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
        // 4. andi(x, x) => x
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
        // 5. ori(x, x) => x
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
        // 6. const_defined: constant(k) => defined(constant(k))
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
        // 7. xori(x, x), defined(x) => constant(0)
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
        // 8. muli(x, 0), defined(x) => constant(0)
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
        // 9. subi(addi(x, y, no_nsw), y) => x
        Pattern {
            name: "undo_add".into(),
            atoms: vec![
                Atom {
                    ctor: addi,
                    cols: vec![
                        Term::Var(0),
                        Term::Var(1),
                        Term::Const(no_nsw),
                        Term::Var(2),
                    ],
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
        // 10. muli(x, pow2) => shli(x, ctz(pow2))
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
        // 11. fold_addi: addi(const(a), const(b), nsw) => const(a + b)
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

    InstcombineFixture {
        table: tbl,
        patterns,
        roots,
        sym,
        constant,
        addi,
        i0,
        i1,
        no_nsw,
        default_loc,
    }
}

fn build_refinement_isel(n_ops: usize) -> (Table, Vec<Pattern>, Vec<u32>) {
    let mut b = Table::builder("ISel");
    let sym = b.add_ctor(CtorSchema::constructor("sym", vec![Type::String]).with_cost(1));
    let imm = b.add_ctor(CtorSchema::constructor("imm", vec![Type::Int]).with_cost(1));
    // High-cost IR ops (spec).
    let ir_add = b.add_ctor(
        CtorSchema::constructor("ir.addi", vec![Type::Node, Type::Node])
            .with_commutative(0, 1)
            .with_cost(20),
    );
    let ir_shl =
        b.add_ctor(CtorSchema::constructor("ir.shli", vec![Type::Node, Type::Node]).with_cost(20));
    let ir_mul = b.add_ctor(
        CtorSchema::constructor("ir.muli", vec![Type::Node, Type::Node])
            .with_commutative(0, 1)
            .with_cost(30),
    );
    // Low-cost machine instructions (refined targets).
    let x86_add = b.add_ctor(
        CtorSchema::constructor("x86.add", vec![Type::Node, Type::Node])
            .with_commutative(0, 1)
            .with_cost(2),
    );
    let x86_shl =
        b.add_ctor(CtorSchema::constructor("x86.shl", vec![Type::Node, Type::Node]).with_cost(2));
    let x86_imul = b.add_ctor(
        CtorSchema::constructor("x86.imul", vec![Type::Node, Type::Node])
            .with_commutative(0, 1)
            .with_cost(4),
    );
    // Fused LEA: addi(x, shli(y, c)) => lea(x, y, c) at cost 2 instead of 4.
    let x86_lea = b.add_ctor(
        CtorSchema::constructor("x86.lea", vec![Type::Node, Type::Node, Type::Node]).with_cost(2),
    );

    let mut tbl = b.build();
    let mut pool = Vec::with_capacity(n_ops + 16);
    for i in 0..16 {
        let s = tbl.intern_string(format!("v{i}"));
        let (_, id) = table_ops::insert(&mut tbl, sym, &[s], None, &[]).expect("sym");
        pool.push(id);
    }
    let i2 = tbl.intern_int(2);
    let (_, c2) = table_ops::insert(&mut tbl, imm, &[i2], None, &[]).expect("c2");

    let mut rng = SEED ^ 0x55AA ^ (n_ops as u64);
    let mut roots = Vec::new();
    for i in 0..n_ops {
        let a = pool[(next_rng(&mut rng) as usize) % pool.len()];
        let b_val = pool[(next_rng(&mut rng) as usize) % pool.len()];
        let (_, res) = match next_rng(&mut rng) % 4 {
            0 => {
                let (_, sh) =
                    table_ops::insert(&mut tbl, ir_shl, &[b_val, c2], None, &[]).expect("shl");
                table_ops::insert(&mut tbl, ir_add, &[a, sh], None, &[]).expect("lea_src")
            }
            1 => table_ops::insert(&mut tbl, ir_add, &[a, b_val], None, &[]).expect("add"),
            2 => table_ops::insert(&mut tbl, ir_shl, &[a, c2], None, &[]).expect("shl"),
            _ => table_ops::insert(&mut tbl, ir_mul, &[a, b_val], None, &[]).expect("mul"),
        };
        pool.push(res);
        if i + 8 >= n_ops {
            roots.push(res);
        }
    }

    let patterns = vec![
        Pattern {
            name: "sel_add".into(),
            atoms: vec![Atom {
                ctor: ir_add,
                cols: vec![Term::Var(0), Term::Var(1), Term::Var(2)],
            }],
            guards: vec![],
            actions: vec![
                Action::Insert {
                    ctor: x86_add,
                    keys: vec![Term::Var(0), Term::Var(1)],
                    out: None,
                    payload: vec![],
                    bind_out: Some(3),
                },
                Action::Refine {
                    spec: Term::Var(2),
                    refined: Term::Var(3),
                },
            ],
        },
        Pattern {
            name: "sel_shl".into(),
            atoms: vec![Atom {
                ctor: ir_shl,
                cols: vec![Term::Var(0), Term::Var(1), Term::Var(2)],
            }],
            guards: vec![],
            actions: vec![
                Action::Insert {
                    ctor: x86_shl,
                    keys: vec![Term::Var(0), Term::Var(1)],
                    out: None,
                    payload: vec![],
                    bind_out: Some(3),
                },
                Action::Refine {
                    spec: Term::Var(2),
                    refined: Term::Var(3),
                },
            ],
        },
        Pattern {
            name: "sel_mul".into(),
            atoms: vec![Atom {
                ctor: ir_mul,
                cols: vec![Term::Var(0), Term::Var(1), Term::Var(2)],
            }],
            guards: vec![],
            actions: vec![
                Action::Insert {
                    ctor: x86_imul,
                    keys: vec![Term::Var(0), Term::Var(1)],
                    out: None,
                    payload: vec![],
                    bind_out: Some(3),
                },
                Action::Refine {
                    spec: Term::Var(2),
                    refined: Term::Var(3),
                },
            ],
        },
        Pattern {
            name: "sel_lea".into(),
            atoms: vec![
                Atom {
                    ctor: ir_shl,
                    cols: vec![Term::Var(1), Term::Var(2), Term::Var(3)],
                },
                Atom {
                    ctor: ir_add,
                    cols: vec![Term::Var(0), Term::Var(3), Term::Var(4)],
                },
            ],
            guards: vec![],
            actions: vec![
                Action::Insert {
                    ctor: x86_lea,
                    keys: vec![Term::Var(0), Term::Var(1), Term::Var(2)],
                    out: None,
                    payload: vec![],
                    bind_out: Some(5),
                },
                Action::Refine {
                    spec: Term::Var(4),
                    refined: Term::Var(5),
                },
            ],
        },
    ];

    (tbl, patterns, roots)
}

fn print_phase_breakdown() {
    let t0 = Instant::now();
    let mut fx = build_instcombine(1000);
    let seed_us = t0.elapsed().as_micros();

    let mut compiled = Vec::new();
    for p in &fx.patterns {
        compiled.extend(join::compile_pattern_variants(&fx.table, p).expect("compile"));
    }

    let t_tr = Instant::now();
    join::prepare_tries(&mut fx.table, &compiled).expect("tries");
    let trie_us = t_tr.elapsed().as_micros();

    let t_m = Instant::now();
    let mut total_matches = 0usize;
    let mut total_unions = 0usize;
    for cp in &compiled {
        let out = join::match_pattern(&fx.table, cp).expect("match");
        total_matches += out.staged_len();
        total_unions += out.union_len();
    }
    let match_us = t_m.elapsed().as_micros();

    let mut fx_sat = build_instcombine(1000);
    let t_sat = Instant::now();
    let rep = egraph::saturate(&mut fx_sat.table, &fx_sat.patterns, 16).expect("sat");
    let sat_us = t_sat.elapsed().as_micros();

    let t_ext = Instant::now();
    let terms = egraph::extract_many(&mut fx_sat.table, &fx_sat.roots).expect("ext");
    let ext_cost: u64 = terms.iter().map(|t| u64::from(t.cost)).sum();
    let ext_us = t_ext.elapsed().as_micros();

    eprintln!(
        "[phase-breakdown instcombine/1000 simd={}] seed={}us r1_trie={}us r1_match={}us(staged={},unions={}) full_sat={}us(iters={},sat={}) extract_many_16={}us(sum_cost={})",
        UnionFind::simd_backend(),
        seed_us,
        trie_us,
        match_us,
        total_matches,
        total_unions,
        sat_us,
        rep.iterations,
        rep.saturated,
        ext_us,
        ext_cost,
    );
}

fn bench_instcombine(c: &mut Criterion, _tma: &TMAMetrics) {
    print_phase_breakdown();

    let mut group = c.benchmark_group("instcombine");
    for &n_ops in &[100usize, 1000, 4000] {
        group.throughput(Throughput::Elements(n_ops as u64));

        group.bench_with_input(BenchmarkId::new("seed", n_ops), &n_ops, |b, &n| {
            b.iter(|| black_box(build_instcombine(n).table.union_find().len()));
        });

        group.bench_with_input(BenchmarkId::new("saturate", n_ops), &n_ops, |b, &n| {
            let template = build_instcombine(n);
            b.iter_batched(
                || template.table.clone(),
                |mut tbl| {
                    let rep = egraph::saturate(&mut tbl, &template.patterns, 16).expect("sat");
                    assert!(rep.saturated);
                    black_box((rep.iterations, tbl.union_find().len()))
                },
                BatchSize::LargeInput,
            );
        });

        group.bench_with_input(BenchmarkId::new("extract_16", n_ops), &n_ops, |b, &n| {
            let mut fx = build_instcombine(n);
            egraph::saturate(&mut fx.table, &fx.patterns, 16).expect("sat");
            b.iter(|| {
                let terms = egraph::extract_many(&mut fx.table, &fx.roots).expect("extract");
                let total: u64 = terms.iter().map(|t| u64::from(t.cost)).sum();
                black_box(total)
            });
        });
    }
    group.finish();
}

fn bench_refinement_isel(c: &mut Criterion, _tma: &TMAMetrics) {
    let mut group = c.benchmark_group("refinement_isel");
    for &n_ops in &[100usize, 500] {
        group.throughput(Throughput::Elements(n_ops as u64));
        let (template, patterns, roots) = build_refinement_isel(n_ops);

        group.bench_with_input(
            BenchmarkId::new("saturate_and_extract", n_ops),
            &n_ops,
            |b, _| {
                b.iter_batched(
                    || template.clone(),
                    |mut tbl| {
                        let rep = egraph::saturate(&mut tbl, &patterns, 16).expect("sat");
                        assert!(rep.saturated);
                        let terms = egraph::extract_many(&mut tbl, &roots).expect("extract");
                        let total: u64 = terms.iter().map(|t| u64::from(t.cost)).sum();
                        black_box(total)
                    },
                    BatchSize::LargeInput,
                );
            },
        );
    }
    group.finish();
}

fn bench_scopes(c: &mut Criterion, _tma: &TMAMetrics) {
    let mut group = c.benchmark_group("scopes");

    // 1. 16 branch arms forked over a 500-op base table.
    let mut fx = build_instcombine(500);
    egraph::saturate(&mut fx.table, &fx.patterns, 16).expect("base sat");
    let (_, c0) = table_ops::insert(&mut fx.table, fx.constant, &[fx.i0], None, &[]).expect("c0");
    let (_, c1) = table_ops::insert(&mut fx.table, fx.constant, &[fx.i1], None, &[]).expect("c1");
    let s0 = fx.table.intern_string("arg0");
    let (_, arg0) = table_ops::insert(&mut fx.table, fx.sym, &[s0], None, &[]).expect("arg0");
    let target_root = fx.roots[0];

    group.throughput(Throughput::Elements(16));
    group.bench_function("branch_arms_16_over_500", |b| {
        b.iter(|| {
            let mut sum = 0u64;
            for arm_idx in 0..16 {
                let assume = if arm_idx % 2 == 0 { c0 } else { c1 };
                let ext = scope::with_scope(&fx.table, |arm| {
                    scope::assume_eq(arm, arg0, assume);
                    egraph::saturate(arm, &fx.patterns, 8)?;
                    egraph::extract(arm, target_root)
                })
                .expect("arm");
                sum += u64::from(ext.cost);
            }
            black_box(sum)
        });
    });

    // 2. Inductive loop-carried constant proof over 16 candidates (8 constant, 8 counters).
    let mut hyps = Vec::with_capacity(16);
    for i in 0..16 {
        let sp = fx.table.intern_string(format!("loop_p{i}"));
        let (_, port) = table_ops::insert(&mut fx.table, fx.sym, &[sp], None, &[]).expect("p");
        let step = if i % 2 == 0 { c0 } else { c1 };
        let (_, back) = table_ops::insert(
            &mut fx.table,
            fx.addi,
            &[port, step, fx.no_nsw],
            None,
            &[fx.default_loc],
        )
        .expect("back");
        hyps.push((port, c0, back));
    }

    group.bench_function("prove_inductive_16_candidates", |b| {
        b.iter_batched(
            || fx.table.clone(),
            |mut tbl| {
                let proved =
                    scope::prove_inductive(&mut tbl, &hyps, &fx.patterns, 8).expect("inductive");
                assert_eq!(proved.len(), 8);
                black_box(proved.len())
            },
            BatchSize::LargeInput,
        );
    });

    group.finish();
}

fn bench_simd_uf(c: &mut Criterion, _tma: &TMAMetrics) {
    const N: usize = 4096;
    let mut rng = SEED ^ 0xCAFE;
    let mut lhs = Vec::with_capacity(N);
    let mut rhs = Vec::with_capacity(N);
    for _ in 0..N {
        lhs.push((next_rng(&mut rng) as usize % N) as u32);
        rhs.push((next_rng(&mut rng) as usize % N) as u32);
    }

    let mut base_uf = UnionFind::new();
    for _ in 0..N {
        base_uf.make_set();
    }

    let mut group = c.benchmark_group("simd_uf");
    group.throughput(Throughput::Elements(N as u64));

    group.bench_function("union_batch_4096", |b| {
        b.iter_batched(
            || base_uf.clone(),
            |mut uf| {
                uf.union_batch(&lhs, &rhs);
                black_box(uf.flatten().len())
            },
            BatchSize::LargeInput,
        );
    });

    let mut populated = base_uf.clone();
    populated.union_batch(&lhs, &rhs);
    let query_ids: Vec<u32> = (0..N as u32).collect();

    group.bench_function("find_batch_4096", |b| {
        b.iter_batched(
            || query_ids.clone(),
            |mut ids| {
                populated.find_batch(&mut ids);
                black_box(ids[N - 1])
            },
            BatchSize::SmallInput,
        );
    });

    // Large-scale UF (2M nodes = 8 MiB `parent`, spilling 1 MiB L2 into L3).
    const LARGE_N: usize = 2_097_152;
    const LARGE_Q: usize = 65_536;
    let mut lrng = SEED ^ 0xBEEF;
    let mut l_lhs = Vec::with_capacity(LARGE_Q);
    let mut l_rhs = Vec::with_capacity(LARGE_Q);
    let mut l_queries = Vec::with_capacity(LARGE_Q);
    let mut large_uf = UnionFind::new();
    for _ in 0..LARGE_N {
        large_uf.make_set();
    }
    // Build depth-3..6 chains across the 8 MiB array so `find_batch` chases L3 lines.
    for _ in 0..(LARGE_N / 2) {
        let a = (next_rng(&mut lrng) as usize % LARGE_N) as u32;
        let b = (next_rng(&mut lrng) as usize % LARGE_N) as u32;
        large_uf.union(a, b);
    }
    for _ in 0..LARGE_Q {
        l_lhs.push((next_rng(&mut lrng) as usize % LARGE_N) as u32);
        l_rhs.push((next_rng(&mut lrng) as usize % LARGE_N) as u32);
        l_queries.push((next_rng(&mut lrng) as usize % LARGE_N) as u32);
    }

    group.throughput(Throughput::Elements(LARGE_Q as u64));
    group.bench_function("find_batch_64k_over_2m", |b| {
        b.iter_batched(
            || l_queries.clone(),
            |mut ids| {
                large_uf.find_batch(&mut ids);
                black_box(ids[LARGE_Q - 1])
            },
            BatchSize::SmallInput,
        );
    });

    group.bench_function("union_batch_64k_over_2m", |b| {
        b.iter_batched(
            || large_uf.clone(),
            |mut uf| black_box(uf.union_batch(&l_lhs, &l_rhs)),
            BatchSize::LargeInput,
        );
    });

    group.finish();
}

fn bench_hash_amac(c: &mut Criterion, _tma: &TMAMetrics) {
    let mut group = c.benchmark_group("hash_amac");

    // 512K rows -> 1M HashSlots (8 MiB) + 2 key cols (4 MiB) = 12 MiB (spills 1 MiB L2 into L3).
    for &n_rows in &[131_072usize, 524_288usize] {
        let mut b = Table::builder("Large");
        let addi =
            b.add_ctor(CtorSchema::constructor("addi", vec![Type::Node, Type::Node]).with_cost(1));
        let mut tbl = b.build();

        let mut nodes = Vec::with_capacity(n_rows + 16);
        for _ in 0..(n_rows + 16) {
            nodes.push(table_ops::make_node(&mut tbl));
        }

        let mut rng = SEED ^ (n_rows as u64);
        let mut k0 = Vec::with_capacity(n_rows);
        let mut k1 = Vec::with_capacity(n_rows);
        for _ in 0..n_rows {
            let a = nodes[(next_rng(&mut rng) as usize) % nodes.len()];
            let b_val = nodes[(next_rng(&mut rng) as usize) % nodes.len()];
            table_ops::insert(&mut tbl, addi, &[a, b_val], None, &[]).expect("ins");
            k0.push(a);
            k1.push(b_val);
        }

        // 64K random lookup queries (50% hits, 50% misses) over the L3-resident table.
        const Q: usize = 65_536;
        let mut q0 = Vec::with_capacity(Q);
        let mut q1 = Vec::with_capacity(Q);
        for i in 0..Q {
            if i.is_multiple_of(2) {
                let idx = (next_rng(&mut rng) as usize) % n_rows;
                q0.push(k0[idx]);
                q1.push(k1[idx]);
            } else {
                q0.push(nodes[(next_rng(&mut rng) as usize) % nodes.len()]);
                q1.push(nodes[(next_rng(&mut rng) as usize) % nodes.len()]);
            }
        }

        group.throughput(Throughput::Elements(Q as u64));
        group.bench_with_input(BenchmarkId::new("lookup_64k", n_rows), &n_rows, |b, _| {
            let mut out = Vec::with_capacity(Q);
            b.iter(|| {
                table_ops::lookup_batch(&tbl, addi, &[&q0, &q1], &mut out).expect("lookup");
                black_box(out.iter().filter(|x| x.is_some()).count())
            });
        });

        // Rebuild/rehash benchmark: union 4096 pairs so keys move and `rehash_and_dedup` runs.
        let mut merge_pairs = Vec::with_capacity(4096);
        for _ in 0..4096 {
            let a = nodes[(next_rng(&mut rng) as usize) % nodes.len()];
            let b_val = nodes[(next_rng(&mut rng) as usize) % nodes.len()];
            merge_pairs.push((a, b_val));
        }

        group.throughput(Throughput::Elements(n_rows as u64));
        group.bench_with_input(BenchmarkId::new("rebuild", n_rows), &n_rows, |b, _| {
            b.iter_batched(
                || {
                    let mut t = tbl.clone();
                    for &(a, b_val) in &merge_pairs {
                        table_ops::union(&mut t, a, b_val);
                    }
                    t
                },
                |mut t| black_box(table_ops::rebuild(&mut t).expect("rebuild")),
                BatchSize::LargeInput,
            );
        });
    }

    group.finish();
}

criterion_group!(
    benches,
    bench_instcombine,
    bench_refinement_isel,
    bench_scopes,
    bench_simd_uf,
    bench_hash_amac
);
criterion_main!(benches);
