//! Benchmarks for Graphlog's standalone 5-stage SIMD SMT engine:
//! - Stage 1: SIMD 8-lane concrete CEGIS fingerprinting (`eval_fingerprint`)
//! - Stage 2: Fast known-bits / interval / difference-logic IR refinement proving
//! - Stage 3-4: Structurally hashed AIG bit-blasting + incremental CDCL QF_BV proving
//! - Incremental prefix-grouped batch obligation checking (`SmtEngine::check_batch`)

use std::hint::black_box;

use criterion::{BenchmarkId, Criterion, Throughput, criterion_group, criterion_main};
use graphlog_core::ops::{smt, table as table_ops};
use graphlog_core::{
    CtorId, CtorSchema, SatResult, SmtBudget, SmtEngine, SmtOpKind, SmtSchema, Table, Type,
};

struct BenchSmt {
    tbl: Table,
    schema: SmtSchema,
    c_sym: CtorId,
    c_bv: CtorId,
    c_eq: CtorId,
    c_and: CtorId,
    c_or: CtorId,
    c_xor: CtorId,
    c_add: CtorId,
    c_sub: CtorId,
    c_shl: CtorId,
    c_ult: CtorId,
    c_uadd_no_ovf: CtorId,
    c_root: CtorId,
    c_fp: CtorId,
}

impl BenchSmt {
    fn new() -> Self {
        let mut b = Table::builder("SmtBench");
        let mut schema = SmtSchema::new();
        let mut add = |name: &str, keys: Vec<Type>, kind: SmtOpKind| -> CtorId {
            let cid = b.add_ctor(CtorSchema::constructor(name, keys).with_cost(1));
            schema.bind(kind, cid);
            cid
        };
        let c_sym = add("sym", vec![Type::Nat, Type::Nat], SmtOpKind::Sym);
        let c_bv = add("bv_const", vec![Type::Nat, Type::Int], SmtOpKind::BvConst);
        let c_eq = add("eq", vec![Type::Node, Type::Node], SmtOpKind::Eq);
        let c_and = add("and", vec![Type::Node, Type::Node], SmtOpKind::And);
        let c_or = add("or", vec![Type::Node, Type::Node], SmtOpKind::Or);
        let c_xor = add("xor", vec![Type::Node, Type::Node], SmtOpKind::Xor);
        let c_add = add("bv_add", vec![Type::Node, Type::Node], SmtOpKind::BvAdd);
        let c_sub = add("bv_sub", vec![Type::Node, Type::Node], SmtOpKind::BvSub);
        let c_shl = add("bv_shl", vec![Type::Node, Type::Node], SmtOpKind::BvShl);
        let c_ult = add("bv_ult", vec![Type::Node, Type::Node], SmtOpKind::BvULt);
        let c_uadd_no_ovf = add(
            "bv_uadd_no_ovf",
            vec![Type::Node, Type::Node],
            SmtOpKind::BvUAddNoOvf,
        );
        let c_root = b.add_ctor(CtorSchema::relation("root", vec![Type::Node]));
        let c_fp = b.add_ctor(CtorSchema::function("fp", vec![Type::Node], Type::Int));
        let tbl = b.build();
        Self {
            tbl,
            schema,
            c_sym,
            c_bv,
            c_eq,
            c_and,
            c_or,
            c_xor,
            c_add,
            c_sub,
            c_shl,
            c_ult,
            c_uadd_no_ovf,
            c_root,
            c_fp,
        }
    }

    fn ins(&mut self, ctor: CtorId, keys: &[u32]) -> u32 {
        table_ops::insert(&mut self.tbl, ctor, keys, None, &[])
            .unwrap()
            .1
    }

    fn bv(&mut self, w: u32, v: i64) -> u32 {
        let iv = self.tbl.intern_int(v);
        self.ins(self.c_bv, &[w, iv])
    }
}

fn bench_fingerprint_cegis(c: &mut Criterion) {
    let mut group = c.benchmark_group("smt_ops/fingerprint_cegis");
    for &n_candidates in &[256usize, 1024] {
        let mut s = BenchSmt::new();
        let x = s.ins(s.c_sym, &[32, 0]);
        let y = s.ins(s.c_sym, &[32, 1]);
        let mut pool = vec![x, y];
        for i in 0..8 {
            pool.push(s.bv(32, i as i64 + 1));
        }
        for i in 0..n_candidates {
            let a = pool[i % pool.len()];
            let b = pool[(i * 7 + 3) % pool.len()];
            let op = match i % 5 {
                0 => s.c_add,
                1 => s.c_sub,
                2 => s.c_and,
                3 => s.c_or,
                _ => s.c_xor,
            };
            let expr = s.ins(op, &[a, b]);
            table_ops::insert(&mut s.tbl, s.c_root, &[expr], None, &[]).unwrap();
            if pool.len() < 128 {
                pool.push(expr);
            }
        }
        group.throughput(Throughput::Elements(n_candidates as u64));
        group.bench_with_input(
            BenchmarkId::from_parameter(n_candidates),
            &n_candidates,
            |b, _| {
                b.iter(|| {
                    let mut tbl = s.tbl.clone();
                    let n =
                        smt::eval_fingerprint(&mut tbl, &s.schema, s.c_root, None, s.c_fp).unwrap();
                    black_box(n);
                });
            },
        );
    }
    group.finish();
}

fn bench_refinement_stage2(c: &mut Criterion) {
    let mut s = BenchSmt::new();
    let x = s.ins(s.c_sym, &[32, 0]);
    let y = s.ins(s.c_sym, &[32, 1]);
    let c1000 = s.bv(32, 1000);
    let ax = s.ins(s.c_ult, &[x, c1000]);
    let ay = s.ins(s.c_ult, &[y, c1000]);
    let no_ovf = s.ins(s.c_uadd_no_ovf, &[x, y]);

    let mut group = c.benchmark_group("smt_ops/refinement_stage2");
    group.bench_function("uadd_no_ovf_i32_bounded", |b| {
        b.iter(|| {
            let out = smt::check_valid(
                black_box(&s.tbl),
                &s.schema,
                no_ovf,
                &[ax, ay],
                SmtBudget::default(),
            )
            .unwrap();
            debug_assert_eq!(out.verdict, SatResult::Unsat);
            black_box(out.verdict);
        });
    });
    group.finish();
}

fn bench_qf_bv_proving(c: &mut Criterion) {
    let mut group = c.benchmark_group("smt_ops/qf_bv_proving");
    for &width in &[8u32, 16, 32] {
        let mut s = BenchSmt::new();
        let x = s.ins(s.c_sym, &[width, 0]);
        let y = s.ins(s.c_sym, &[width, 1]);
        // Classic bitvector identity: `(x & y) + (x | y) == x + y`
        let x_and_y = s.ins(s.c_and, &[x, y]);
        let x_or_y = s.ins(s.c_or, &[x, y]);
        let lhs = s.ins(s.c_add, &[x_and_y, x_or_y]);
        let rhs = s.ins(s.c_add, &[x, y]);
        let eq = s.ins(s.c_eq, &[lhs, rhs]);

        group.bench_with_input(
            BenchmarkId::new("and_plus_or_eq_add", width),
            &width,
            |b, _| {
                b.iter(|| {
                    let out = smt::check_valid(
                        black_box(&s.tbl),
                        &s.schema,
                        eq,
                        &[],
                        SmtBudget::default(),
                    )
                    .unwrap();
                    debug_assert_eq!(out.verdict, SatResult::Unsat);
                    black_box(out.verdict);
                });
            },
        );
    }
    group.finish();
}

fn bench_incremental_batch(c: &mut Criterion) {
    let mut s = BenchSmt::new();
    let x = s.ins(s.c_sym, &[16, 0]);
    let y = s.ins(s.c_sym, &[16, 1]);
    let c1000 = s.bv(16, 1000);
    let ax = s.ins(s.c_ult, &[x, c1000]);
    let ay = s.ins(s.c_ult, &[y, c1000]);
    let prefix = vec![ax, ay];

    let mut queries = Vec::with_capacity(32);
    for k in 0..32u32 {
        let ck = s.bv(16, (k as i64 + 1) * 10);
        let xk = s.ins(s.c_add, &[x, ck]);
        let lhs = s.ins(s.c_add, &[xk, xk]);
        let one = s.bv(16, 1);
        let rhs = s.ins(s.c_shl, &[xk, one]);
        let q = s.ins(s.c_eq, &[lhs, rhs]);
        queries.push((q, prefix.clone()));
    }

    let mut group = c.benchmark_group("smt_ops/incremental_batch");
    group.throughput(Throughput::Elements(queries.len() as u64));
    group.bench_function("32_prefix_shared_16bit_queries", |b| {
        b.iter(|| {
            let mut engine = SmtEngine::new();
            let outs = engine
                .check_batch(
                    black_box(&s.tbl),
                    &s.schema,
                    &queries,
                    true,
                    SmtBudget::default(),
                )
                .unwrap();
            black_box(outs.len());
        });
    });
    group.finish();
}

criterion_group!(
    benches,
    bench_fingerprint_cegis,
    bench_refinement_stage2,
    bench_qf_bv_proving,
    bench_incremental_batch
);
criterion_main!(benches);
