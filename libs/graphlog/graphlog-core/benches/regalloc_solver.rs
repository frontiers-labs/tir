//! Head-to-head benchmarks for register-allocation engine primitives:
//! 1. 1D `IntervalOverlap` sweep-line vs relational Datalog interval-overlap join.
//! 2. `graphlog_core::ops::wcsp` (bitmask PBQP R0/R1/R2/RN, explicit & compressed class domains)
//!    vs `tir_egglog`'s `solve_wcsp` on realistic x86-64, ARM64, and RVV-aliasing regalloc graphs.

use std::collections::HashMap;
use std::hint::black_box;

use criterion::{Criterion, Throughput, criterion_group, criterion_main};
use graphlog_core::ops::graph::{self, PointMatch};
use graphlog_core::ops::wcsp::{self, ClassDomainSpec, WcspSpec};
use graphlog_core::ops::{egraph, table as table_ops};
use graphlog_core::{Action, Atom, CtorSchema, Guard, Pattern, Table, Term, Type};
use tir_egglog::{Database, Executable, SolveSpec};

struct SyntheticRaInstance {
    n_vars: usize,
    // (var, class_id): 0 = scalar reg class, 1 = pair reg class (RVV VRM2)
    var_classes: Vec<(u32, u32)>,
    // (class_id, reg_val, base_cost)
    class_doms: Vec<(u32, u32, i64)>,
    // (var, forbidden_reg)
    forbids: Vec<(u32, u32)>,
    // (var, val, cost) for Spill/Remat or pinned single-reg overrides
    extra_doms: Vec<(u32, u32, i64)>,
    // Full explicit (var, val, cost) domain rows for apples-to-apples comparison
    explicit_doms: Vec<(u32, u32, i64)>,
    conflicts: Vec<(u32, u32)>,
    val_conflicts: Vec<(u32, u32)>,
    equals: Vec<(u32, u32)>,
    affinities: Vec<(u32, u32, i64)>,
}

// Generates a realistic SSA + Port register allocation WCSP matching `regalloc.cdsl`:
// - `n_vals` SSA values with overlapping live intervals across basic blocks (register pressure ~n_regs + 2)
// - 2 instruction ports per value (def port + use port) with affinity 500*w to their value
// - Two-address tied operands (`equal`), periodic call clobbers (`forbid`), fixed ABI pins,
//   rematerializable constants, and optional RVV LMUL=2 overlapping register pairs.
type RegFileSpec = (Vec<(u32, u32)>, Vec<(u32, u32, i64)>);

fn build_reg_file(n_regs: u32, n_pair_regs: u32) -> RegFileSpec {
    let mut val_conflicts = Vec::new();
    for r in 0..n_regs {
        val_conflicts.push((r, r));
    }
    for p in 0..n_pair_regs {
        let pair_id = n_regs + p;
        let lane0 = (p * 2) % n_regs;
        let lane1 = (p * 2 + 1) % n_regs;
        val_conflicts.extend([
            (pair_id, pair_id),
            (pair_id, lane0),
            (lane0, pair_id),
            (pair_id, lane1),
            (lane1, pair_id),
        ]);
    }
    let mut class_doms = Vec::new();
    for r in 0..n_regs {
        let callee_saved_cost = if r >= n_regs / 2 { 10 } else { 1 };
        class_doms.push((0, r, callee_saved_cost));
    }
    for p in 0..n_pair_regs {
        let pair_id = n_regs + p;
        let cost = if p >= n_pair_regs / 2 { 12 } else { 2 };
        class_doms.push((1, pair_id, cost));
    }
    (val_conflicts, class_doms)
}

fn build_ra_instance(
    n_vals: usize,
    n_regs: u32,
    n_pair_regs: u32,
    two_addr_ties: bool,
) -> SyntheticRaInstance {
    let spill_val = n_regs + n_pair_regs;
    let remat_val = spill_val + 1;
    let n_vars = n_vals * 3; // [0..n_vals): Val, [n_vals..2*n_vals): DefPort, [2*n_vals..3*n_vals): UsePort
    let (val_conflicts, class_doms) = build_reg_file(n_regs, n_pair_regs);

    // Synthetic live intervals: sliding window producing realistic peak pressure around n_regs + 3.
    let window = (n_regs as usize).min(20) + 3;
    let mut intervals: Vec<(u32, u32)> = Vec::with_capacity(n_vals);
    for v in 0..n_vals {
        let s = (v * 4) as u32;
        let span = match v % 5 {
            0 => window * 4 + 8,
            1 => (window / 2) * 4 + 4,
            2 => 16,
            3 => (window * 3 / 4) * 4 + 4,
            _ => 12,
        };
        intervals.push((s, s + span as u32));
    }

    let mut var_classes = Vec::with_capacity(n_vars);
    let mut forbids = Vec::new();
    let mut extra_doms = Vec::new();
    let mut explicit_doms = Vec::new();
    let mut conflicts = Vec::new();
    let mut equals = Vec::new();
    let mut affinities = Vec::new();

    for (v, &(s, e)) in intervals.iter().enumerate() {
        let v_id = v as u32;
        let dport = (n_vals + v) as u32;
        let uport = (2 * n_vals + v) as u32;
        let is_pair = n_pair_regs > 0 && v % 6 == 0;
        let cls = u32::from(is_pair);
        let weight: i64 = if v % 8 < 3 { 10 } else { 1 }; // loop-weighted
        let is_remat = !is_pair && v % 7 == 0;

        // Call clobber every 16th instruction forbids caller-saved regs 0..4 on values live across it.
        let mut v_forbid = [false; 4];
        for call_idx in 1..(n_vals / 16).max(1) {
            let pt = (call_idx * 16 * 4) as u32;
            if s < pt && pt < e {
                for r in 0..4u32.min(n_regs) {
                    if !is_pair {
                        v_forbid[r as usize] = true;
                    }
                }
            }
        }

        var_classes.push((v_id, cls));
        for r in 0..4u32.min(n_regs) {
            if v_forbid[r as usize] {
                forbids.push((v_id, r));
            }
        }
        if is_remat {
            extra_doms.push((v_id, remat_val, 20 * weight + 10));
        } else {
            extra_doms.push((v_id, spill_val, 1000 * weight + 500));
        }

        // Explicit domain expansion for `v_id`.
        for &(c, r, bc) in &class_doms {
            if c == cls && (r >= 4 || !v_forbid[r as usize]) {
                explicit_doms.push((v_id, r, bc));
            }
        }
        if is_remat {
            explicit_doms.push((v_id, remat_val, 20 * weight + 10));
        } else {
            explicit_doms.push((v_id, spill_val, 1000 * weight + 500));
        }

        // Def port & use port: occasional hard pin (e.g. ABI arg / x86 cl / div rax).
        let pin_use = !is_pair && v % 19 == 5;
        if pin_use {
            let pinned_reg = (v as u32) % 4;
            extra_doms.push((uport, pinned_reg, 0));
            explicit_doms.push((uport, pinned_reg, 0));
        } else {
            var_classes.push((uport, cls));
            for &(c, r, bc) in &class_doms {
                if c == cls {
                    explicit_doms.push((uport, r, bc));
                }
            }
        }
        var_classes.push((dport, cls));
        for &(c, r, bc) in &class_doms {
            if c == cls {
                explicit_doms.push((dport, r, bc));
            }
        }

        // Port-to-value affinities (`500 * w`) + copy/edge affinities (`100..200 * w`).
        affinities.push((dport, v_id, 500 * weight));
        let src_val = if v > 0 { (v - 1) as u32 } else { 0 };
        if v > 0 && ((n_pair_regs > 0 && (v - 1) % 6 == 0) == is_pair) {
            affinities.push((uport, src_val, 500 * weight));
            if two_addr_ties && !pin_use && v % 3 == 1 {
                equals.push((dport, uport));
            }
            if v % 4 == 2 {
                affinities.push((v_id, src_val, 200 * weight));
            }
        } else {
            affinities.push((uport, v_id, 500 * weight));
        }
    }

    add_ra_conflicts(&intervals, n_vals, window, &mut conflicts);

    SyntheticRaInstance {
        n_vars,
        var_classes,
        class_doms,
        forbids,
        extra_doms,
        explicit_doms,
        conflicts,
        val_conflicts,
        equals,
        affinities,
    }
}

fn add_ra_conflicts(
    intervals: &[(u32, u32)],
    n_vals: usize,
    window: usize,
    conflicts: &mut Vec<(u32, u32)>,
) {
    for (i, &(s1, e1)) in intervals.iter().enumerate() {
        let dport_i = (n_vals + i) as u32;
        let uport_i = (2 * n_vals + i) as u32;
        let max_j = (i + window + 4).min(n_vals);
        for (j, &(s2, e2)) in intervals.iter().enumerate().take(max_j).skip(i + 1) {
            if s1 < e2 && s2 < e1 {
                conflicts.push((i as u32, j as u32));
            }
        }
        let min_k = i.saturating_sub(window + 4);
        for (k, &(sk, ek)) in intervals.iter().enumerate().take(i).skip(min_k) {
            if sk < s1 && s1 < ek {
                conflicts.push((dport_i, k as u32));
                if k + 1 != i {
                    conflicts.push((uport_i, k as u32));
                }
            }
        }
    }
}

fn build_graphlog_tables(inst: &SyntheticRaInstance, compressed: bool) -> (Table, WcspSpec) {
    let mut b = Table::builder("RaBench");
    let dom_c = b.add_ctor(CtorSchema::relation(
        "dom",
        vec![Type::Nat, Type::Nat, Type::Int],
    ));
    let var_cls_c = b.add_ctor(CtorSchema::relation("var_cls", vec![Type::Nat, Type::Nat]));
    let cls_dom_c = b.add_ctor(CtorSchema::relation(
        "cls_dom",
        vec![Type::Nat, Type::Nat, Type::Int],
    ));
    let forbid_c = b.add_ctor(CtorSchema::relation("forbid", vec![Type::Nat, Type::Nat]));
    let conf_c = b.add_ctor(CtorSchema::relation("conf", vec![Type::Nat, Type::Nat]));
    let vconf_c = b.add_ctor(CtorSchema::relation("vconf", vec![Type::Nat, Type::Nat]));
    let eq_c = b.add_ctor(CtorSchema::relation("eq", vec![Type::Nat, Type::Nat]));
    let aff_c = b.add_ctor(CtorSchema::relation(
        "aff",
        vec![Type::Nat, Type::Nat, Type::Int],
    ));
    let mut tbl = b.build();

    if compressed {
        for &(v, c) in &inst.var_classes {
            table_ops::insert(&mut tbl, var_cls_c, &[v, c], None, &[]).unwrap();
        }
        for &(c, r, cost) in &inst.class_doms {
            let ic = tbl.intern_int(cost);
            table_ops::insert(&mut tbl, cls_dom_c, &[c, r, ic], None, &[]).unwrap();
        }
        for &(v, r) in &inst.forbids {
            table_ops::insert(&mut tbl, forbid_c, &[v, r], None, &[]).unwrap();
        }
        for &(v, val, cost) in &inst.extra_doms {
            let ic = tbl.intern_int(cost);
            table_ops::insert(&mut tbl, dom_c, &[v, val, ic], None, &[]).unwrap();
        }
    } else {
        for &(v, val, cost) in &inst.explicit_doms {
            let ic = tbl.intern_int(cost);
            table_ops::insert(&mut tbl, dom_c, &[v, val, ic], None, &[]).unwrap();
        }
    }
    for &(a, b_v) in &inst.conflicts {
        table_ops::insert(&mut tbl, conf_c, &[a, b_v], None, &[]).unwrap();
    }
    for &(a, b_v) in &inst.val_conflicts {
        table_ops::insert(&mut tbl, vconf_c, &[a, b_v], None, &[]).unwrap();
    }
    for &(a, b_v) in &inst.equals {
        table_ops::insert(&mut tbl, eq_c, &[a, b_v], None, &[]).unwrap();
    }
    for &(a, b_v, w) in &inst.affinities {
        let iw = tbl.intern_int(w);
        table_ops::insert(&mut tbl, aff_c, &[a, b_v, iw], None, &[]).unwrap();
    }

    let spec = WcspSpec {
        domain_ctor: Some(dom_c),
        class_domain: compressed.then_some(ClassDomainSpec {
            var_class_ctor: var_cls_c,
            class_domain_ctor: cls_dom_c,
            forbid_ctor: Some(forbid_c),
        }),
        conflict_ctor: conf_c,
        val_conflict_ctor: vconf_c,
        equal_ctor: Some(eq_c),
        affinity_ctor: Some(aff_c),
    };
    (tbl, spec)
}

fn build_egglog_db(inst: &SyntheticRaInstance) -> Database {
    let mut db = Database::new();
    let i64_s = db.sort("i64").unwrap();
    let dom = db.add_relation("RegDom", &[i64_s, i64_s, i64_s]);
    let conf = db.add_relation("RegConflict", &[i64_s, i64_s]);
    let vconf = db.add_relation("RegValConflict", &[i64_s, i64_s]);
    let eq = db.add_relation("RegEqual", &[i64_s, i64_s]);
    let aff = db.add_relation("RegAffinity", &[i64_s, i64_s, i64_s]);
    let _sol = db.add_relation("RegSol", &[i64_s, i64_s]);

    for &(v, val, cost) in &inst.explicit_doms {
        let row = [db.base(v as i64), db.base(val as i64), db.base(cost)];
        db.insert(dom, &row).unwrap();
    }
    for &(a, b_v) in &inst.conflicts {
        let row = [db.base(a as i64), db.base(b_v as i64)];
        db.insert(conf, &row).unwrap();
    }
    for &(a, b_v) in &inst.val_conflicts {
        let row = [db.base(a as i64), db.base(b_v as i64)];
        db.insert(vconf, &row).unwrap();
    }
    for &(a, b_v) in &inst.equals {
        let row = [db.base(a as i64), db.base(b_v as i64)];
        db.insert(eq, &row).unwrap();
    }
    for &(a, b_v, w) in &inst.affinities {
        let row = [db.base(a as i64), db.base(b_v as i64), db.base(w)];
        db.insert(aff, &row).unwrap();
    }
    db
}

fn verify_and_cost(inst: &SyntheticRaInstance, assign: &HashMap<u32, u32>) -> i64 {
    assert_eq!(assign.len(), inst.n_vars, "every variable must be assigned");
    let mut dom_cost: HashMap<(u32, u32), i64> = HashMap::with_capacity(inst.explicit_doms.len());
    for &(v, val, c) in &inst.explicit_doms {
        dom_cost
            .entry((v, val))
            .and_modify(|e| *e = (*e).min(c))
            .or_insert(c);
    }
    let mut vconf_set: HashMap<u32, Vec<u32>> = HashMap::new();
    for &(a, b_v) in &inst.val_conflicts {
        vconf_set.entry(a).or_default().push(b_v);
    }
    let mut total = 0i64;
    for (&v, &val) in assign {
        let &c = dom_cost
            .get(&(v, val))
            .unwrap_or_else(|| panic!("invalid domain choice ({v}, {val})"));
        total += c;
    }
    for &(a, b_v) in &inst.equals {
        assert_eq!(assign[&a], assign[&b_v], "tied equality violated");
    }
    for &(a, b_v) in &inst.conflicts {
        let va = assign[&a];
        let vb = assign[&b_v];
        if let Some(cs) = vconf_set.get(&va) {
            assert!(
                !cs.contains(&vb),
                "conflict violated on ({a}={va}, {b_v}={vb})"
            );
        }
    }
    for &(a, b_v, w) in &inst.affinities {
        if assign[&a] != assign[&b_v] {
            total += w;
        }
    }
    total
}

fn bench_wcsp_suite(c: &mut Criterion) {
    let cases = [
        ("x86_600var", 200usize, 14u32, 0u32, true),
        ("rvv_alias_900var", 300usize, 24u32, 12u32, false),
        ("arm64_1800var", 600usize, 28u32, 0u32, false),
    ];

    let egg_exec = Executable::empty().solve_wcsp(SolveSpec {
        domain: "RegDom",
        conflict: "RegConflict",
        val_conflict: "RegValConflict",
        equal: "RegEqual",
        affinity: "RegAffinity",
        output: "RegSol",
    });

    for (name, n_vals, n_regs, n_pair_regs, two_addr) in cases {
        let inst = build_ra_instance(n_vals, n_regs, n_pair_regs, two_addr);
        let (gl_exp_tbl, gl_exp_spec) = build_graphlog_tables(&inst, false);
        let (gl_cls_tbl, gl_cls_spec) = build_graphlog_tables(&inst, true);
        let egg_base_db = build_egglog_db(&inst);

        // Verify 100% hard-constraint validity and print objective cost comparison.
        let gl_exp_sol = wcsp::solve_wcsp(&gl_exp_tbl, gl_exp_spec)
            .unwrap()
            .expect("graphlog explicit solved");
        let gl_exp_map: HashMap<u32, u32> = gl_exp_sol.assignments().collect();
        let gl_exp_cost = verify_and_cost(&inst, &gl_exp_map);

        let gl_cls_sol = wcsp::solve_wcsp(&gl_cls_tbl, gl_cls_spec)
            .unwrap()
            .expect("graphlog class_dom solved");
        let gl_cls_map: HashMap<u32, u32> = gl_cls_sol.assignments().collect();
        let gl_cls_cost = verify_and_cost(&inst, &gl_cls_map);
        assert_eq!(gl_exp_cost, gl_cls_cost);

        let mut egg_check = egg_base_db.clone();
        egg_exec.run(&mut egg_check).unwrap();
        let sol_tid = egg_check.table("RegSol").unwrap();
        let mut egg_map = HashMap::with_capacity(inst.n_vars);
        for row in egg_check.rows(sol_tid) {
            if !row.is_subsumed() {
                let vs: Vec<_> = row.values().collect();
                let var = egg_check.base_value::<i64>(vs[0]) as u32;
                let val = egg_check.base_value::<i64>(vs[1]) as u32;
                egg_map.insert(var, val);
            }
        }
        let egg_cost = verify_and_cost(&inst, &egg_map);
        eprintln!(
            "[{name}] vars={} explicit_dom_rows={} conflicts={} | cost: graphlog_pbqp={gl_exp_cost}, tir_egglog={egg_cost}",
            inst.n_vars,
            inst.explicit_doms.len(),
            inst.conflicts.len(),
        );

        let mut group = c.benchmark_group(format!("regalloc_solver/{name}"));
        group.sample_size(20);
        group.throughput(Throughput::Elements(inst.n_vars as u64));

        group.bench_function("graphlog_pbqp_class_dom", |b| {
            b.iter(|| {
                black_box(
                    wcsp::solve_wcsp(black_box(&gl_cls_tbl), gl_cls_spec)
                        .unwrap()
                        .unwrap(),
                )
            });
        });
        group.bench_function("graphlog_pbqp_explicit", |b| {
            b.iter(|| {
                black_box(
                    wcsp::solve_wcsp(black_box(&gl_exp_tbl), gl_exp_spec)
                        .unwrap()
                        .unwrap(),
                )
            });
        });
        group.bench_function("tir_egglog_solve_wcsp", |b| {
            b.iter(|| {
                let mut db = egg_base_db.clone();
                egg_exec.run(&mut db).unwrap();
                black_box(db)
            });
        });
        group.finish();
    }
}

fn bench_interval_overlap_vs_datalog(c: &mut Criterion) {
    let n_blocks = 256u32;
    let live_per_blk = 16u32;

    let mut b = Table::builder("IvBench");
    let iv_c = b.add_ctor(CtorSchema::relation(
        "LiveSeg",
        vec![Type::Nat, Type::Nat, Type::Nat, Type::Nat],
    ));
    let pt_c = b.add_ctor(CtorSchema::relation(
        "ClobPt",
        vec![Type::Nat, Type::Nat, Type::Nat],
    ));
    let conf_c = b.add_ctor(CtorSchema::relation("Conf", vec![Type::Nat, Type::Nat]));
    let lt_ext = b.add_extern(std::sync::Arc::new(|_tbl: &Table, args: &[u32]| {
        Some(u32::from(args[0] < args[1]))
    }));
    let mut base_tbl = b.build();

    for blk in 0..n_blocks {
        for i in 0..live_per_blk {
            let id = blk * live_per_blk + i;
            let s = i * 4;
            let e = s + 24;
            table_ops::insert(&mut base_tbl, iv_c, &[blk, id, s, e], None, &[]).unwrap();
        }
        for k in 0..4u32 {
            table_ops::insert(&mut base_tbl, pt_c, &[blk, k * 16 + 6, k], None, &[]).unwrap();
        }
    }

    // Datalog pairwise overlap rule matching `regalloc.cdsl::conf_val_val`:
    //   Conf(v1, v2) :- LiveSeg(b, v1, s1, e1), LiveSeg(b, v2, s2, e2), v1 < v2, s1 < e2, s2 < e1
    let dl_rule = Pattern {
        name: "conf_val_val".into(),
        atoms: vec![
            Atom {
                ctor: iv_c,
                cols: vec![Term::Var(0), Term::Var(1), Term::Var(2), Term::Var(3)],
            },
            Atom {
                ctor: iv_c,
                cols: vec![Term::Var(0), Term::Var(4), Term::Var(5), Term::Var(6)],
            },
        ],
        guards: vec![
            Guard::ExternPred {
                func: lt_ext,
                args: vec![Term::Var(1), Term::Var(4)],
            },
            Guard::ExternPred {
                func: lt_ext,
                args: vec![Term::Var(2), Term::Var(6)],
            },
            Guard::ExternPred {
                func: lt_ext,
                args: vec![Term::Var(5), Term::Var(3)],
            },
        ],
        actions: vec![Action::Insert {
            ctor: conf_c,
            keys: vec![Term::Var(1), Term::Var(4)],
            out: None,
            payload: vec![],
            bind_out: None,
        }],
    };

    // Parity verification before timing.
    let mut dl_tbl = base_tbl.clone();
    egraph::saturate(&mut dl_tbl, std::slice::from_ref(&dl_rule), 1).unwrap();
    let sweep_res =
        graph::compute_interval_overlap(&base_tbl, iv_c, None, PointMatch::StrictInside, true)
            .unwrap();
    assert_eq!(
        sweep_res.interval_pairs().len(),
        dl_tbl.partition(conf_c).unwrap().len()
    );

    let mut group = c.benchmark_group("regalloc_solver/interval_overlap_256blk_4096iv");
    group.sample_size(20);
    group.throughput(Throughput::Elements((n_blocks * live_per_blk) as u64));

    group.bench_function("sweep_line_with_clobbers", |b| {
        b.iter(|| {
            black_box(
                graph::compute_interval_overlap(
                    black_box(&base_tbl),
                    iv_c,
                    Some(pt_c),
                    PointMatch::StrictInside,
                    true,
                )
                .unwrap(),
            )
        });
    });
    group.bench_function("datalog_live_seg_join", |b| {
        let pats = [dl_rule.clone()];
        b.iter(|| {
            let mut t = base_tbl.clone();
            black_box(egraph::saturate(&mut t, &pats, 1).unwrap());
        });
    });
    group.finish();
}

criterion_group!(benches, bench_interval_overlap_vs_datalog, bench_wcsp_suite);
criterion_main!(benches);
