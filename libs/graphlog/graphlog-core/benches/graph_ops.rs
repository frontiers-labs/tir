//! Benchmarks for vectorized graph & dataflow operators (`DomTree`, `SccGraph` + SIMD
//! reachability, `BitsetDataflow`) vs relational Datalog transitive closure / propagation.

use std::hint::black_box;

use criterion::{BenchmarkId, Criterion, Throughput, criterion_group, criterion_main};
use graphlog_core::ops::graph::{self, DataflowDirection, DataflowMeet};
use graphlog_core::ops::{egraph, table as table_ops};
use graphlog_core::{Action, Atom, CtorId, CtorSchema, Pattern, Table, Term, Type};

// Builds a realistic structured-with-loops CFG of `n_blocks` basic blocks:
// diamonds every 4 blocks + loop backedges every 8 blocks + occasional cross-jumps.
fn build_cfg_table(n_blocks: usize, n_vars: usize) -> (Table, CtorId, CtorId, CtorId, CtorId) {
    let mut b = Table::builder("CfgBench");
    let edge = b.add_ctor(CtorSchema::relation("edge", vec![Type::Nat, Type::Nat]));
    let gen_c = b.add_ctor(CtorSchema::relation("gen", vec![Type::Nat, Type::Nat]));
    let kill_c = b.add_ctor(CtorSchema::relation("kill", vec![Type::Nat, Type::Nat]));
    let reach = b.add_ctor(CtorSchema::relation("reach", vec![Type::Nat, Type::Nat]));
    let mut tbl = b.build();

    let nb = n_blocks as u32;
    for i in 0..nb.saturating_sub(1) {
        if i % 4 == 0 && i + 3 < nb {
            // Diamond: i -> i+1, i -> i+2, i+1 -> i+3, i+2 -> i+3
            table_ops::insert(&mut tbl, edge, &[i, i + 1], None, &[]).unwrap();
            table_ops::insert(&mut tbl, edge, &[i, i + 2], None, &[]).unwrap();
            table_ops::insert(&mut tbl, edge, &[i + 1, i + 3], None, &[]).unwrap();
            table_ops::insert(&mut tbl, edge, &[i + 2, i + 3], None, &[]).unwrap();
        } else if i % 4 == 3 {
            table_ops::insert(&mut tbl, edge, &[i, i + 1], None, &[]).unwrap();
        }
        // Loop backedge every 8 blocks.
        if i >= 7 && i % 8 == 7 {
            table_ops::insert(&mut tbl, edge, &[i, i - 7], None, &[]).unwrap();
        }
    }

    if n_vars > 0 {
        let nv = n_vars as u32;
        for blk in 0..nb {
            // 3 uses and 2 defs per block distributed across `0..n_vars`.
            let v0 = (blk * 7) % nv;
            let v1 = (blk * 13 + 3) % nv;
            let v2 = (blk * 29 + 11) % nv;
            table_ops::insert(&mut tbl, gen_c, &[blk, v0], None, &[]).unwrap();
            table_ops::insert(&mut tbl, gen_c, &[blk, v1], None, &[]).unwrap();
            table_ops::insert(&mut tbl, gen_c, &[blk, v2], None, &[]).unwrap();
            let k0 = (blk * 11 + 5) % nv;
            let k1 = (blk * 19 + 1) % nv;
            table_ops::insert(&mut tbl, kill_c, &[blk, k0], None, &[]).unwrap();
            table_ops::insert(&mut tbl, kill_c, &[blk, k1], None, &[]).unwrap();
        }
    }

    (tbl, edge, gen_c, kill_c, reach)
}

fn bench_reachability_vs_datalog(c: &mut Criterion) {
    let mut group = c.benchmark_group("graph_ops/reachability");
    for &n_blocks in &[128usize, 256] {
        let (base_tbl, edge, _, _, reach) = build_cfg_table(n_blocks, 0);

        // Relational Datalog transitive closure rules:
        //   reach(u, v) :- edge(u, v)
        //   reach(u, w) :- reach(u, v), edge(v, w)
        let r_base = Pattern {
            name: "reach_base".into(),
            atoms: vec![Atom {
                ctor: edge,
                cols: vec![Term::Var(0), Term::Var(1)],
            }],
            guards: vec![],
            actions: vec![Action::Insert {
                ctor: reach,
                keys: vec![Term::Var(0), Term::Var(1)],
                out: None,
                payload: vec![],
                bind_out: None,
            }],
        };
        let r_step = Pattern {
            name: "reach_step".into(),
            atoms: vec![
                Atom {
                    ctor: reach,
                    cols: vec![Term::Var(0), Term::Var(1)],
                },
                Atom {
                    ctor: edge,
                    cols: vec![Term::Var(1), Term::Var(2)],
                },
            ],
            guards: vec![],
            actions: vec![Action::Insert {
                ctor: reach,
                keys: vec![Term::Var(0), Term::Var(2)],
                out: None,
                payload: vec![],
                bind_out: None,
            }],
        };

        // Parity assertion before timing.
        let mut dl_tbl = base_tbl.clone();
        egraph::saturate(&mut dl_tbl, &[r_base.clone(), r_step.clone()], n_blocks + 4).unwrap();
        let scc = graph::compute_scc(&base_tbl, edge).unwrap();
        let bit_reach = scc.reachability();
        let mut bit_pairs = 0usize;
        for u in 0..n_blocks as u32 {
            for v in 0..n_blocks as u32 {
                let got = bit_reach.reaches_strict(u, v);
                if got {
                    bit_pairs += 1;
                }
                let expected = table_ops::lookup(&dl_tbl, reach, &[u, v])
                    .unwrap()
                    .is_some();
                assert_eq!(got, expected, "reachability mismatch on ({u}, {v})");
            }
        }
        assert_eq!(bit_pairs, dl_tbl.partition(reach).unwrap().len());

        group.throughput(Throughput::Elements(n_blocks as u64));
        group.bench_with_input(
            BenchmarkId::new("simd_scc_reachability", n_blocks),
            &n_blocks,
            |b, _| {
                b.iter(|| {
                    let s = graph::compute_scc(black_box(&base_tbl), edge).unwrap();
                    black_box(s.reachability())
                });
            },
        );
        group.bench_with_input(
            BenchmarkId::new("datalog_transitive_closure", n_blocks),
            &n_blocks,
            |b, _| {
                let pats = [r_base.clone(), r_step.clone()];
                b.iter(|| {
                    let mut t = base_tbl.clone();
                    black_box(egraph::saturate(&mut t, &pats, n_blocks + 4).unwrap());
                });
            },
        );
    }
    group.finish();
}

fn bench_dataflow_vs_datalog(c: &mut Criterion) {
    let mut group = c.benchmark_group("graph_ops/dataflow_may");

    // 1. Direct apples-to-apples parity & speedup vs relational Datalog propagation (no kill):
    //    out(b, f) :- gen(b, f)
    //    out(b, f) :- edge(b, s), out(s, f)
    {
        let n_blocks = 256usize;
        let n_vars = 256usize;
        let (base_tbl, edge, gen_c, _, live_rel) = build_cfg_table(n_blocks, n_vars);

        let r_gen = Pattern {
            name: "df_gen".into(),
            atoms: vec![Atom {
                ctor: gen_c,
                cols: vec![Term::Var(0), Term::Var(1)],
            }],
            guards: vec![],
            actions: vec![Action::Insert {
                ctor: live_rel,
                keys: vec![Term::Var(0), Term::Var(1)],
                out: None,
                payload: vec![],
                bind_out: None,
            }],
        };
        let r_prop = Pattern {
            name: "df_prop".into(),
            atoms: vec![
                Atom {
                    ctor: edge,
                    cols: vec![Term::Var(0), Term::Var(1)],
                },
                Atom {
                    ctor: live_rel,
                    cols: vec![Term::Var(1), Term::Var(2)],
                },
            ],
            guards: vec![],
            actions: vec![Action::Insert {
                ctor: live_rel,
                keys: vec![Term::Var(0), Term::Var(2)],
                out: None,
                payload: vec![],
                bind_out: None,
            }],
        };

        let mut dl_tbl = base_tbl.clone();
        egraph::saturate(&mut dl_tbl, &[r_gen.clone(), r_prop.clone()], n_blocks + 4).unwrap();
        let df_res = graph::solve_bitset_dataflow(
            &base_tbl,
            edge,
            gen_c,
            None,
            DataflowDirection::Backward,
            DataflowMeet::Union,
        )
        .unwrap();
        let mut count = 0usize;
        for blk in 0..n_blocks as u32 {
            for v in 0..n_vars as u32 {
                let got = df_res.in_has(blk, v);
                if got {
                    count += 1;
                }
                let expected = table_ops::lookup(&dl_tbl, live_rel, &[blk, v])
                    .unwrap()
                    .is_some();
                assert_eq!(got, expected, "dataflow mismatch on ({blk}, {v})");
            }
        }
        assert_eq!(count, dl_tbl.partition(live_rel).unwrap().len());

        group.throughput(Throughput::Elements((n_blocks * n_vars) as u64));
        group.bench_function("simd_bitset_256blk_256var", |b| {
            b.iter(|| {
                black_box(
                    graph::solve_bitset_dataflow(
                        black_box(&base_tbl),
                        edge,
                        gen_c,
                        None,
                        DataflowDirection::Backward,
                        DataflowMeet::Union,
                    )
                    .unwrap(),
                )
            });
        });
        group.bench_function("datalog_256blk_256var", |b| {
            let pats = [r_gen.clone(), r_prop.clone()];
            b.iter(|| {
                let mut t = base_tbl.clone();
                black_box(egraph::saturate(&mut t, &pats, n_blocks + 4).unwrap());
            });
        });
    }

    // 2. Large compiler-scale liveness with gen + kill (512..2,000 blocks x 512..1,024 vars).
    for &(n_blocks, n_vars) in &[(512usize, 512usize), (2000usize, 1024usize)] {
        let (tbl, edge, gen_c, kill_c, _) = build_cfg_table(n_blocks, n_vars);
        group.throughput(Throughput::Elements((n_blocks * n_vars) as u64));
        group.bench_with_input(
            BenchmarkId::new(
                "simd_liveness_gen_kill",
                format!("{n_blocks}blk_{n_vars}var"),
            ),
            &(n_blocks, n_vars),
            |b, _| {
                b.iter(|| {
                    black_box(
                        graph::solve_bitset_dataflow(
                            black_box(&tbl),
                            edge,
                            gen_c,
                            Some(kill_c),
                            DataflowDirection::Backward,
                            DataflowMeet::Union,
                        )
                        .unwrap(),
                    )
                });
            },
        );
    }

    group.finish();
}

fn bench_dom_tree(c: &mut Criterion) {
    let mut group = c.benchmark_group("graph_ops/dom_tree");
    for &n_blocks in &[500usize, 2000, 8000] {
        let (tbl, edge, _, _, _) = build_cfg_table(n_blocks, 0);
        group.throughput(Throughput::Elements(n_blocks as u64));
        group.bench_with_input(
            BenchmarkId::new("chk_euler_df", n_blocks),
            &n_blocks,
            |b, _| {
                b.iter(|| black_box(graph::compute_dom_tree(black_box(&tbl), edge, 0).unwrap()));
            },
        );
    }
    group.finish();
}

criterion_group!(
    benches,
    bench_reachability_vs_datalog,
    bench_dataflow_vs_datalog,
    bench_dom_tree
);
criterion_main!(benches);
