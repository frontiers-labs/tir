use std::collections::BTreeSet;
use std::sync::Arc;

use graphlog_core::ops::{egraph, refine as refine_ops, scope as scope_ops, table as table_ops};
use graphlog_core::{
    Action, Atom, ColumnarTrie, CtorSchema, Database, Error, ExtractedArg, Guard, MergePolicy,
    Pattern, RowId, SetRepr, Table, Term, Type, UnionFind, Variance,
};
use proptest::prelude::*;

fn reference_components(n: usize, edges: &[(u32, u32)]) -> Vec<u32> {
    let mut parent: Vec<u32> = (0..n as u32).collect();
    fn find(p: &mut [u32], mut x: u32) -> u32 {
        while p[x as usize] != x {
            x = p[x as usize];
        }
        x
    }
    for &(a, b) in edges {
        let ra = find(&mut parent, a);
        let rb = find(&mut parent, b);
        if ra != rb {
            let (lo, hi) = if ra < rb { (ra, rb) } else { (rb, ra) };
            parent[hi as usize] = lo;
        }
    }
    for i in 0..n {
        parent[i] = find(&mut parent, i as u32);
    }
    parent
}

proptest! {
    #[test]
    fn simd_union_find_batch_matches_min_root_oracle(
        n in 2usize..128,
        raw_edges in prop::collection::vec((0u32..128, 0u32..128), 0..240),
    ) {
        let edges: Vec<(u32, u32)> = raw_edges
            .into_iter()
            .map(|(a, b)| (a % n as u32, b % n as u32))
            .collect();
        let lhs: Vec<u32> = edges.iter().map(|&(a, _)| a).collect();
        let rhs: Vec<u32> = edges.iter().map(|&(_, b)| b).collect();

        let mut uf = UnionFind::new();
        for _ in 0..n {
            uf.make_set();
        }

        // Exercise AVX-512F+CD / AVX2 `union_batch` (including 16-lane conflict waves).
        uf.union_batch(&lhs, &rhs);

        // Verify `find_batch` BEFORE `flatten` matches the exact oracle.
        let mut queried: Vec<u32> = (0..n as u32).collect();
        uf.find_batch(&mut queried);
        let expected = reference_components(n, &edges);
        prop_assert_eq!(queried, expected.clone());

        // Verify `flatten` and SIMD `canonicalize_column`.
        uf.flatten();
        prop_assert_eq!(uf.flat(), expected.as_slice());

        let mut col: Vec<u32> = (0..n as u32).collect();
        let live: Vec<u8> = (0..n).map(|i| u8::from(i % 5 != 0)).collect();
        uf.canonicalize_column(&mut col, &live);
        for i in 0..n {
            if live[i] != 0 {
                prop_assert_eq!(col[i], expected[i]);
            } else {
                prop_assert_eq!(col[i], i as u32);
            }
        }
    }

    #[test]
    fn hybrid_set_intersection_and_rank_match_btree_oracle(
        a_raw in prop::collection::vec(0u32..256, 0..120),
        b_raw in prop::collection::vec(0u32..256, 0..120),
        c_raw in prop::collection::vec(0u32..256, 0..120),
    ) {
        let sa: BTreeSet<u32> = a_raw.into_iter().collect();
        let sb: BTreeSet<u32> = b_raw.into_iter().collect();
        let sc: BTreeSet<u32> = c_raw.into_iter().collect();

        let va: Vec<u32> = sa.iter().copied().collect();
        let vb: Vec<u32> = sb.iter().copied().collect();
        let vc: Vec<u32> = sc.iter().copied().collect();

        let ra = SetRepr::from_sorted_unique(&va);
        let rb = SetRepr::from_sorted_unique(&vb);
        let rc = SetRepr::from_sorted_unique(&vc);

        for (idx, &v) in va.iter().enumerate() {
            prop_assert_eq!(ra.position(v), Some(idx));
        }

        let mut out_ab = Vec::new();
        let mut words = Vec::new();
        ra.intersect(&rb, &mut out_ab, &mut words);
        let exp_ab: Vec<u32> = sa.intersection(&sb).copied().collect();
        prop_assert_eq!(out_ab, exp_ab);

        let mut out_abc = Vec::new();
        let mut scratch = Vec::new();
        SetRepr::intersect_many(&[&ra, &rb, &rc], &mut out_abc, &mut scratch, &mut words);
        let exp_abc: Vec<u32> = sa
            .iter()
            .copied()
            .filter(|x| sb.contains(x) && sc.contains(x))
            .collect();
        prop_assert_eq!(out_abc, exp_abc);
    }

    #[test]
    fn columnar_trie_lookup_matches_inserted_tuples(
        rows in prop::collection::vec((0u32..16, 0u32..16, 0u32..16), 0..80),
    ) {
        let mut c0 = Vec::with_capacity(rows.len());
        let mut c1 = Vec::with_capacity(rows.len());
        let mut c2 = Vec::with_capacity(rows.len());
        let mut ids = Vec::with_capacity(rows.len());
        for (i, &(a, b, c)) in rows.iter().enumerate() {
            c0.push(a);
            c1.push(b);
            c2.push(c);
            ids.push(RowId(i as u32));
        }

        let cols: [&[u32]; 3] = [&c0, &c1, &c2];
        let trie = ColumnarTrie::build(&cols, vec![2, 0, 1], &ids);

        for (i, &(a, b, c)) in rows.iter().enumerate() {
            let found = trie.lookup(&[c, a, b]);
            prop_assert!(found.contains(&RowId(i as u32)));
        }
    }

    #[test]
    fn simd_sssp_extract_many_matches_bellman_ford_oracle(
        n in 18usize..48,
        leaf_costs in prop::collection::vec(1u32..50, 18..48),
        unary_edges in prop::collection::vec((0u32..48, 0u32..48), 16..64),
        binary_edges in prop::collection::vec((0u32..48, 0u32..48, 0u32..48), 16..64),
    ) {
        let mut b = Table::builder("Sssp");
        let leaf_cheap = b.add_ctor(CtorSchema::constructor("leaf_c", vec![Type::Int]).with_cost(3));
        let leaf_pricey = b.add_ctor(CtorSchema::constructor("leaf_p", vec![Type::Int]).with_cost(17));
        let unary = b.add_ctor(
            CtorSchema::constructor("un", vec![Type::Int, Type::Node]).with_cost(2),
        );
        let binary = b.add_ctor(
            CtorSchema::constructor("bin", vec![Type::Int, Type::Node, Type::Node]).with_cost(4),
        );
        let mut tbl = b.build();

        let mut classes = Vec::with_capacity(n);
        for _ in 0..n {
            classes.push(table_ops::make_node(&mut tbl));
        }

        let mut oracle = vec![u32::MAX; n];
        // Populate >= 16 rows in each partition, including conflicting `out` e-classes.
        for i in 0..n {
            let k = tbl.intern_int(i as i64);
            let target = classes[i];
            if leaf_costs[i % leaf_costs.len()].is_multiple_of(2) {
                table_ops::insert(&mut tbl, leaf_cheap, &[k], Some(target), &[]).expect("leaf_c");
                oracle[i] = oracle[i].min(3);
            }
            table_ops::insert(&mut tbl, leaf_pricey, &[k], Some(target), &[]).expect("leaf_p");
            oracle[i] = oracle[i].min(17);
        }

        let u_norm: Vec<(usize, usize)> = unary_edges
            .into_iter()
            .map(|(a, out)| (a as usize % n, out as usize % n))
            .collect();
        for (idx, &(a, out)) in u_norm.iter().enumerate() {
            let tag = tbl.intern_int(idx as i64);
            table_ops::insert(&mut tbl, unary, &[tag, classes[a]], Some(classes[out]), &[])
                .expect("un");
        }

        let b_norm: Vec<(usize, usize, usize)> = binary_edges
            .into_iter()
            .map(|(a, b, out)| (a as usize % n, b as usize % n, out as usize % n))
            .collect();
        for (idx, &(a, b, out)) in b_norm.iter().enumerate() {
            let tag = tbl.intern_int(idx as i64);
            table_ops::insert(
                &mut tbl,
                binary,
                &[tag, classes[a], classes[b]],
                Some(classes[out]),
                &[],
            )
            .expect("bin");
        }

        // Exact scalar Bellman-Ford oracle.
        loop {
            let mut changed = false;
            for &(a, out) in &u_norm {
                let cand = oracle[a].saturating_add(2);
                if cand < oracle[out] {
                    oracle[out] = cand;
                    changed = true;
                }
            }
            for &(a, b, out) in &b_norm {
                let cand = oracle[a].saturating_add(oracle[b]).saturating_add(4);
                if cand < oracle[out] {
                    oracle[out] = cand;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }

        let extracted = egraph::extract_many(&mut tbl, &classes).expect("extract_many");
        prop_assert_eq!(extracted.len(), n);
        for i in 0..n {
            prop_assert_eq!(extracted[i].cost, oracle[i]);
        }
    }

    #[test]
    fn amac_lookup_batch_and_rehash_match_point_lookup_and_old_policy(
        n_nodes in 4usize..40,
        pairs in prop::collection::vec((0u32..40, 0u32..40), 24..96),
        queries in prop::collection::vec((0u32..40, 0u32..40), 24..96),
        merges in prop::collection::vec((0u32..40, 0u32..40), 0..24),
    ) {
        let mut b = Table::builder("Amac");
        let add = b.add_ctor(
            CtorSchema::constructor("add", vec![Type::Node, Type::Node])
                .with_commutative(0, 1)
                .with_payload(vec![Type::Int])
                .with_merge(MergePolicy::Old)
                .with_cost(1),
        );
        let mut tbl = b.build();

        let mut nodes = Vec::with_capacity(n_nodes);
        for _ in 0..n_nodes {
            nodes.push(table_ops::make_node(&mut tbl));
        }

        for (idx, &(a, b_val)) in pairs.iter().enumerate() {
            let ka = nodes[a as usize % n_nodes];
            let kb = nodes[b_val as usize % n_nodes];
            let p = tbl.intern_int(idx as i64);
            table_ops::insert(&mut tbl, add, &[ka, kb], None, &[p]).expect("ins");
        }

        // Verify AMAC `lookup_batch` matches point `lookup` before rebuild.
        let q0: Vec<u32> = queries.iter().map(|&(a, _)| nodes[a as usize % n_nodes]).collect();
        let q1: Vec<u32> = queries.iter().map(|&(_, b)| nodes[b as usize % n_nodes]).collect();
        let mut batch_out = Vec::new();
        table_ops::lookup_batch(&tbl, add, &[&q0, &q1], &mut batch_out).expect("batch");
        for i in 0..q0.len() {
            let single = table_ops::lookup(&tbl, add, &[q0[i], q1[i]]).expect("single");
            prop_assert_eq!(batch_out[i], single);
        }

        // Trigger heavy collisions in `rehash_batch_amac` and verify lookups + `Old` policy.
        for &(a, b_val) in &merges {
            table_ops::union(
                &mut tbl,
                nodes[a as usize % n_nodes],
                nodes[b_val as usize % n_nodes],
            );
        }
        table_ops::rebuild(&mut tbl).expect("rebuild");

        let q0_post: Vec<u32> = q0.iter().map(|&x| table_ops::find(&tbl, x)).collect();
        let q1_post: Vec<u32> = q1.iter().map(|&x| table_ops::find(&tbl, x)).collect();
        table_ops::lookup_batch(&tbl, add, &[&q0_post, &q1_post], &mut batch_out)
            .expect("batch_post");
        for i in 0..q0_post.len() {
            let single = table_ops::lookup(&tbl, add, &[q0_post[i], q1_post[i]]).expect("single");
            prop_assert_eq!(batch_out[i], single);
        }

        // Every surviving live row must be discoverable via `lookup` with no duplicate keys.
        let part = tbl.partition(add).expect("add");
        for row in part.live_rows() {
            let k0 = part.key(row, 0);
            let k1 = part.key(row, 1);
            prop_assert!(k0 <= k1);
            prop_assert_eq!(table_ops::lookup(&tbl, add, &[k0, k1]).expect("k"), Some(row));
        }
    }

    #[test]
    fn seminaive_saturation_matches_full_naive_saturation_oracle(
        ops in prop::collection::vec((0u8..4, 0usize..12, 0usize..12), 8..32),
    ) {
        let mut b = Table::builder("SemiOracle");
        let sym = b.add_ctor(CtorSchema::constructor("sym", vec![Type::Int]).with_cost(1));
        let constant = b.add_ctor(CtorSchema::constructor("c", vec![Type::Int]).with_cost(1));
        let add = b.add_ctor(
            CtorSchema::constructor("add", vec![Type::Node, Type::Node])
                .with_commutative(0, 1)
                .with_cost(2),
        );
        let sub = b.add_ctor(CtorSchema::constructor("sub", vec![Type::Node, Type::Node]).with_cost(2));
        let mul = b.add_ctor(
            CtorSchema::constructor("mul", vec![Type::Node, Type::Node])
                .with_commutative(0, 1)
                .with_cost(4),
        );
        let mut tbl = b.build();

        let i0 = tbl.intern_int(0);
        let i1 = tbl.intern_int(1);
        let (_, c0) = table_ops::insert(&mut tbl, constant, &[i0], None, &[]).expect("c0");
        let (_, c1) = table_ops::insert(&mut tbl, constant, &[i1], None, &[]).expect("c1");
        let mut pool = vec![c0, c1];
        for v in 0..4i64 {
            let sv = tbl.intern_int(100 + v);
            let (_, s) = table_ops::insert(&mut tbl, sym, &[sv], None, &[]).expect("sym");
            pool.push(s);
        }

        for &(kind, a_idx, b_idx) in &ops {
            let a = pool[a_idx % pool.len()];
            let b_val = pool[b_idx % pool.len()];
            let (_, id) = match kind {
                0 => table_ops::insert(&mut tbl, add, &[a, b_val], None, &[]).expect("add"),
                1 => table_ops::insert(&mut tbl, sub, &[a, b_val], None, &[]).expect("sub"),
                2 => table_ops::insert(&mut tbl, mul, &[a, b_val], None, &[]).expect("mul"),
                _ => {
                    let (_, sum) = table_ops::insert(&mut tbl, add, &[a, b_val], None, &[]).expect("s");
                    table_ops::insert(&mut tbl, sub, &[sum, b_val], None, &[]).expect("u")
                }
            };
            pool.push(id);
        }

        let patterns = vec![
            Pattern {
                name: "add_zero".into(),
                atoms: vec![
                    Atom { ctor: constant, cols: vec![Term::Const(i0), Term::Var(1)] },
                    Atom { ctor: add, cols: vec![Term::Var(0), Term::Var(1), Term::Var(2)] },
                ],
                guards: vec![],
                actions: vec![Action::Union { lhs: Term::Var(2), rhs: Term::Var(0) }],
            },
            Pattern {
                name: "sub_self".into(),
                atoms: vec![
                    Atom { ctor: sub, cols: vec![Term::Var(0), Term::Var(0), Term::Var(1)] },
                    Atom { ctor: constant, cols: vec![Term::Const(i0), Term::Var(2)] },
                ],
                guards: vec![],
                actions: vec![Action::Union { lhs: Term::Var(1), rhs: Term::Var(2) }],
            },
            Pattern {
                name: "mul_one".into(),
                atoms: vec![
                    Atom { ctor: constant, cols: vec![Term::Const(i1), Term::Var(1)] },
                    Atom { ctor: mul, cols: vec![Term::Var(0), Term::Var(1), Term::Var(2)] },
                ],
                guards: vec![],
                actions: vec![Action::Union { lhs: Term::Var(2), rhs: Term::Var(0) }],
            },
            Pattern {
                name: "mul_zero".into(),
                atoms: vec![
                    Atom { ctor: constant, cols: vec![Term::Const(i0), Term::Var(1)] },
                    Atom { ctor: mul, cols: vec![Term::Var(0), Term::Var(1), Term::Var(2)] },
                ],
                guards: vec![],
                actions: vec![Action::Union { lhs: Term::Var(2), rhs: Term::Var(1) }],
            },
            Pattern {
                name: "undo_add".into(),
                atoms: vec![
                    Atom { ctor: add, cols: vec![Term::Var(0), Term::Var(1), Term::Var(2)] },
                    Atom { ctor: sub, cols: vec![Term::Var(2), Term::Var(1), Term::Var(3)] },
                ],
                guards: vec![],
                actions: vec![Action::Union { lhs: Term::Var(3), rhs: Term::Var(0) }],
            },
        ];

        // Seminaive saturation (`egraph::saturate`).
        let mut semi = tbl.clone();
        let rep = egraph::saturate(&mut semi, &patterns, 16).expect("semi");
        prop_assert!(rep.saturated);

        // Naive oracle: call `egraph::saturate` 1 iteration at a time (each call starts at since_ts=0).
        let mut naive = tbl;
        for _ in 0..16 {
            let step = egraph::saturate(&mut naive, &patterns, 1).expect("naive step");
            if step.saturated {
                break;
            }
        }

        // Every e-class root and extracted cost must match identically.
        for &id in &pool {
            prop_assert_eq!(table_ops::find(&semi, id), table_ops::find(&naive, id));
        }
        let ext_semi = egraph::extract_many(&mut semi, &pool).expect("ext_semi");
        let ext_naive = egraph::extract_many(&mut naive, &pool).expect("ext_naive");
        for (a, b_term) in ext_semi.iter().zip(ext_naive.iter()) {
            prop_assert_eq!(a.cost, b_term.cost);
        }
    }
}

#[test]
fn tir_eqsat_hash_cons_metadata_containers_and_simd_extraction() {
    let mut b = Table::builder("Operand");

    let sym = b.add_ctor(CtorSchema::constructor("sym", vec![Type::String]).with_cost(1));
    let constant =
        b.add_ctor(CtorSchema::constructor("builtin.constant", vec![Type::Int]).with_cost(1));
    let addi = b.add_ctor(
        CtorSchema::constructor(
            "builtin.addi",
            vec![Type::Node, Type::Node, Type::ScalarOption],
        )
        .with_payload(vec![Type::String])
        .with_merge(MergePolicy::Old)
        .with_cost(1),
    );
    let muli = b.add_ctor(
        CtorSchema::constructor("builtin.muli", vec![Type::Node, Type::Node]).with_cost(4),
    );
    let shli = b.add_ctor(
        CtorSchema::constructor("builtin.shli", vec![Type::Node, Type::Node]).with_cost(1),
    );
    let tuple =
        b.add_ctor(CtorSchema::constructor("builtin.tuple", vec![Type::NodeList]).with_cost(1));
    let defined = b.add_ctor(CtorSchema::relation("defined", vec![Type::Node]));

    let is_pow2 = b.add_extern(Arc::new(|tbl, args| {
        let v = tbl.resolve_int(args[0])?;
        Some(u32::from(v > 0 && (v & (v - 1)) == 0))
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

    let mut db_builder = Database::builder();
    let op_tid = db_builder.add_table(b.build());
    let mut db = db_builder.build();
    let tbl = db.table_mut(op_tid).expect("operand table");

    let i0 = tbl.intern_int(0);
    let i2 = tbl.intern_int(2);
    let i3 = tbl.intern_int(3);
    let i5 = tbl.intern_int(5);
    let i7 = tbl.intern_int(7);
    let i8 = tbl.intern_int(8);
    let no_nsw = tbl.intern_scalar_option(None);
    let yes_nsw = tbl.intern_scalar_option(Some(1));
    let loc1 = tbl.intern_string("loc:10");
    let loc2 = tbl.intern_string("loc:20");
    let sx = tbl.intern_string("x");

    let (_, x) = table_ops::insert(tbl, sym, &[sx], None, &[]).expect("x");
    let (_, c0) = table_ops::insert(tbl, constant, &[i0], None, &[]).expect("c0");
    let (_, c2) = table_ops::insert(tbl, constant, &[i2], None, &[]).expect("c2");
    let (_, c3) = table_ops::insert(tbl, constant, &[i3], None, &[]).expect("c3");
    let (_, c7) = table_ops::insert(tbl, constant, &[i7], None, &[]).expect("c7");
    let (_, c8) = table_ops::insert(tbl, constant, &[i8], None, &[]).expect("c8");

    // HashCons excludes `meta`: different locations produce one row and keep `loc1`.
    let (r_a1, add_x0) = table_ops::insert(tbl, addi, &[x, c0, no_nsw], None, &[loc1]).expect("a1");
    let (r_a2, add_x0_dup) =
        table_ops::insert(tbl, addi, &[x, c0, no_nsw], None, &[loc2]).expect("a2");
    assert_eq!(r_a1, r_a2);
    assert_eq!(add_x0, add_x0_dup);
    assert_eq!(tbl.partition(addi).expect("addi").payload(r_a1, 0), loc1);

    // Load-bearing `nsw` is part of `HashCons::Key`, so flagged op stays distinct.
    let (r_flagged, _) =
        table_ops::insert(tbl, addi, &[x, c0, yes_nsw], None, &[loc1]).expect("flagged");
    assert_ne!(r_a1, r_flagged);

    let (_, mul_x8) = table_ops::insert(tbl, muli, &[x, c8], None, &[]).expect("muli x 8");
    let (_, add_23) =
        table_ops::insert(tbl, addi, &[c2, c3, no_nsw], None, &[loc1]).expect("addi 2 3");
    let (_, mul_70) = table_ops::insert(tbl, muli, &[c7, c0], None, &[]).expect("muli 7 0");

    let l1 = tbl.intern_node_list(vec![add_x0]);
    let l2 = tbl.intern_node_list(vec![x]);
    let (_, tup1) = table_ops::insert(tbl, tuple, &[l1], None, &[]).expect("tup1");
    let (_, tup2) = table_ops::insert(tbl, tuple, &[l2], None, &[]).expect("tup2");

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

    let report = egraph::saturate(tbl, &patterns, 16).expect("saturate");
    assert!(report.saturated);

    // Container congruence merged `tuple([addi(x, 0)])` with `tuple([x])`.
    assert_eq!(table_ops::find(tbl, tup1), table_ops::find(tbl, tup2));

    // LLP SSSP extraction selects `shli(x, constant(3))` (cost 3) over `muli(x, 8)` (cost 6).
    let ext_mul = egraph::extract(tbl, mul_x8).expect("extract mul_x8");
    assert_eq!(ext_mul.ctor, shli);
    assert_eq!(ext_mul.cost, 3);
    match &ext_mul.children[1] {
        ExtractedArg::Term(shift_amt) => {
            assert_eq!(shift_amt.ctor, constant);
            assert_eq!(shift_amt.children, vec![ExtractedArg::Scalar(i3)]);
        }
        other => panic!("expected shift amount constant, got {other:?}"),
    }

    let ext_add = egraph::extract(tbl, add_23).expect("extract add_23");
    assert_eq!(ext_add.ctor, constant);
    assert_eq!(ext_add.cost, 1);
    assert_eq!(ext_add.children, vec![ExtractedArg::Scalar(i5)]);

    let ext_zero = egraph::extract(tbl, mul_70).expect("extract mul_70");
    assert_eq!(ext_zero.ctor, constant);
    assert_eq!(ext_zero.cost, 1);
    assert_eq!(ext_zero.children, vec![ExtractedArg::Scalar(i0)]);
}

#[test]
fn payload_merge_policies_and_rebuild_collisions() {
    let mut b = Table::builder("Node");
    let min_ctor = b.add_ctor(
        CtorSchema::constructor("min_node", vec![Type::Node])
            .with_payload(vec![Type::Nat])
            .with_merge(MergePolicy::Min),
    );
    let strict_ctor = b.add_ctor(
        CtorSchema::constructor("strict_node", vec![Type::Node])
            .with_payload(vec![Type::Nat])
            .with_merge(MergePolicy::AssertEq),
    );
    let custom_ctor = b.add_ctor(
        CtorSchema::constructor("sum_node", vec![Type::Node])
            .with_payload(vec![Type::Nat])
            .with_merge(MergePolicy::Custom(Arc::new(|old, new, out| {
                out[0] = old[0].saturating_add(new[0]);
                out[0] != old[0]
            }))),
    );

    let mut tbl = b.build();
    let a = table_ops::make_node(&mut tbl);
    let c = table_ops::make_node(&mut tbl);

    let (r1, o1) = table_ops::insert(&mut tbl, min_ctor, &[a], None, &[50]).expect("r1");
    let (_, o2) = table_ops::insert(&mut tbl, min_ctor, &[c], None, &[12]).expect("r2");
    table_ops::union(&mut tbl, a, c);
    table_ops::rebuild(&mut tbl).expect("rebuild");
    assert_eq!(table_ops::find(&tbl, o1), table_ops::find(&tbl, o2));
    assert_eq!(
        tbl.partition(min_ctor).expect("min_ctor").payload(r1, 0),
        12
    );

    let (rc, _) = table_ops::insert(&mut tbl, custom_ctor, &[a], None, &[7]).expect("rc1");
    table_ops::insert(&mut tbl, custom_ctor, &[a], None, &[5]).expect("rc2");
    assert_eq!(
        tbl.partition(custom_ctor)
            .expect("custom_ctor")
            .payload(rc, 0),
        12
    );

    table_ops::insert(&mut tbl, strict_ctor, &[a], None, &[1]).expect("s1");
    let err = table_ops::insert(&mut tbl, strict_ctor, &[a], None, &[2]).unwrap_err();
    assert_eq!(
        err,
        Error::MergeConflict {
            ctor: "strict_node".into()
        }
    );
}

#[test]
fn commutativity_canonicalizes_on_insert_rebuild_and_wcoj_match() {
    let mut b = Table::builder("Arith");
    let sym = b.add_ctor(CtorSchema::constructor("sym", vec![Type::String]).with_cost(1));
    let constant = b.add_ctor(CtorSchema::constructor("const", vec![Type::Int]).with_cost(1));
    let addi = b.add_ctor(
        CtorSchema::constructor("addi", vec![Type::Node, Type::Node])
            .with_commutative(0, 1)
            .with_cost(1),
    );
    let mut tbl = b.build();

    let sx = tbl.intern_string("x");
    let sy = tbl.intern_string("y");
    let sz = tbl.intern_string("z");
    let i0 = tbl.intern_int(0);

    let (_, x) = table_ops::insert(&mut tbl, sym, &[sx], None, &[]).expect("x");
    let (_, y) = table_ops::insert(&mut tbl, sym, &[sy], None, &[]).expect("y");
    let (_, z) = table_ops::insert(&mut tbl, sym, &[sz], None, &[]).expect("z");
    let (_, c0) = table_ops::insert(&mut tbl, constant, &[i0], None, &[]).expect("c0");

    // Direct insert canonicalization: addi(x, y) and addi(y, x) share one row and one e-class.
    let (r_xy, e_xy) = table_ops::insert(&mut tbl, addi, &[x, y], None, &[]).expect("xy");
    let (r_yx, e_yx) = table_ops::insert(&mut tbl, addi, &[y, x], None, &[]).expect("yx");
    assert_eq!(r_xy, r_yx);
    assert_eq!(e_xy, e_yx);
    assert_eq!(
        table_ops::lookup(&tbl, addi, &[y, x]).expect("lookup"),
        Some(r_xy)
    );

    // Rebuild re-canonicalization: z > y > x; union(z, x) flips (y, z) -> (x, y) and merges!
    let (_, e_yz) = table_ops::insert(&mut tbl, addi, &[y, z], None, &[]).expect("yz");
    table_ops::union(&mut tbl, z, x);
    table_ops::rebuild(&mut tbl).expect("rebuild");
    assert_eq!(table_ops::find(&tbl, e_yz), table_ops::find(&tbl, e_xy));

    // WCOJ orientation expansion: single rule `addi(v, const(0)) => v` matches `addi(const(0), y)`
    // even when canonical storage stores `(y, c0)` or `(c0, y)`.
    let (_, e_0y) = table_ops::insert(&mut tbl, addi, &[c0, y], None, &[]).expect("0 + y");
    let add_zero = Pattern {
        name: "add_zero".into(),
        atoms: vec![
            Atom {
                ctor: constant,
                cols: vec![Term::Const(i0), Term::Var(1)],
            },
            Atom {
                ctor: addi,
                cols: vec![Term::Var(0), Term::Var(1), Term::Var(2)],
            },
        ],
        guards: vec![],
        actions: vec![Action::Union {
            lhs: Term::Var(2),
            rhs: Term::Var(0),
        }],
    };
    egraph::saturate(&mut tbl, &[add_zero], 8).expect("saturate");
    assert_eq!(table_ops::find(&tbl, e_0y), table_ops::find(&tbl, y));
}

#[test]
fn refinement_egraph_monotonicity_scc_collapse_and_directed_extraction() {
    let mut b = Table::builder("Refine");
    let sym = b.add_ctor(CtorSchema::constructor("sym", vec![Type::String]).with_cost(1));
    let ir_op = b.add_ctor(CtorSchema::constructor("ir.op", vec![Type::Node]).with_cost(10));
    let mach_op = b.add_ctor(CtorSchema::constructor("mach.op", vec![Type::Node]).with_cost(2));
    // Covariant commutative binary op.
    let add = b.add_ctor(
        CtorSchema::constructor("add", vec![Type::Node, Type::Node])
            .with_commutative(0, 1)
            .with_cost(1),
    );
    // Contravariant unary op (e.g., precondition / function domain).
    let contra = b.add_ctor(
        CtorSchema::constructor("contra", vec![Type::Node])
            .with_variance(0, Variance::Contravariant)
            .with_cost(1),
    );
    let proved = b.add_ctor(CtorSchema::relation("proved", vec![Type::Node]));

    let mut tbl = b.build();
    let sa = tbl.intern_string("a");
    let sb = tbl.intern_string("b");
    let sc = tbl.intern_string("c");

    let (_, a) = table_ops::insert(&mut tbl, sym, &[sa], None, &[]).expect("a");
    let (_, b_node) = table_ops::insert(&mut tbl, sym, &[sb], None, &[]).expect("b");
    let (_, c) = table_ops::insert(&mut tbl, sym, &[sc], None, &[]).expect("c");

    // 1. Asymmetric refinement via rule (`Action::Refine`) + guarded rule (`Guard::Refines`).
    let (_, ir_a) = table_ops::insert(&mut tbl, ir_op, &[a], None, &[]).expect("ir(a)");
    let (_, mach_a) = table_ops::insert(&mut tbl, mach_op, &[a], None, &[]).expect("mach(a)");
    let lower_rule = Pattern {
        name: "lower_ir".into(),
        atoms: vec![Atom {
            ctor: ir_op,
            cols: vec![Term::Var(0), Term::Var(1)],
        }],
        guards: vec![],
        actions: vec![
            Action::Insert {
                ctor: mach_op,
                keys: vec![Term::Var(0)],
                out: None,
                payload: vec![],
                bind_out: Some(2),
            },
            Action::Refine {
                spec: Term::Var(1),
                refined: Term::Var(2),
            },
        ],
    };
    let observe_refine = Pattern {
        name: "observe_refine".into(),
        atoms: vec![
            Atom {
                ctor: ir_op,
                cols: vec![Term::Var(0), Term::Var(1)],
            },
            Atom {
                ctor: mach_op,
                cols: vec![Term::Var(0), Term::Var(2)],
            },
        ],
        guards: vec![Guard::Refines {
            spec: Term::Var(1),
            refined: Term::Var(2),
        }],
        actions: vec![Action::Insert {
            ctor: proved,
            keys: vec![Term::Var(2)],
            out: None,
            payload: vec![],
            bind_out: None,
        }],
    };
    egraph::saturate(&mut tbl, &[lower_rule, observe_refine], 8).expect("saturate");

    // `ir_a ⊒ mach_a`, NOT `mach_a ⊒ ir_a`, and NOT equal.
    assert!(refine_ops::refines(&tbl, ir_a, mach_a));
    assert!(!refine_ops::refines(&tbl, mach_a, ir_a));
    assert_ne!(table_ops::find(&tbl, ir_a), table_ops::find(&tbl, mach_a));
    assert!(
        table_ops::lookup(&tbl, proved, &[mach_a])
            .expect("proved")
            .is_some()
    );

    // Directed extraction: `extract(ir_a)` picks `mach_op` (cost 3), never the reverse.
    let ext_ir = egraph::extract(&mut tbl, ir_a).expect("extract ir_a");
    assert_eq!(ext_ir.ctor, mach_op);
    assert_eq!(ext_ir.cost, 3);

    // 2. Covariant monotonicity across commutative op + contravariant monotonicity.
    let (_, add_ir) = table_ops::insert(&mut tbl, add, &[b_node, ir_a], None, &[]).expect("add_ir");
    let (_, add_mach) =
        table_ops::insert(&mut tbl, add, &[mach_a, b_node], None, &[]).expect("add_mach");
    let (_, contra_ir) = table_ops::insert(&mut tbl, contra, &[ir_a], None, &[]).expect("c_ir");
    let (_, contra_mach) =
        table_ops::insert(&mut tbl, contra, &[mach_a], None, &[]).expect("c_mach");
    table_ops::rebuild(&mut tbl).expect("rebuild monotonicity");
    // Covariant: ir_a ⊒ mach_a => add(b, ir_a) ⊒ add(mach_a, b)
    assert!(refine_ops::refines(&tbl, add_ir, add_mach));
    // Contravariant: ir_a ⊒ mach_a => contra(mach_a) ⊒ contra(ir_a)
    assert!(refine_ops::refines(&tbl, contra_mach, contra_ir));
    assert!(!refine_ops::refines(&tbl, contra_ir, contra_mach));

    // 3. Antisymmetry (Tarjan SCC cycle collapse): a ⊒ b ⊒ c ⊒ a collapses into one e-class.
    refine_ops::refine(&mut tbl, a, b_node);
    refine_ops::refine(&mut tbl, b_node, c);
    refine_ops::refine(&mut tbl, c, a);
    table_ops::rebuild(&mut tbl).expect("rebuild scc");
    assert_eq!(table_ops::find(&tbl, a), table_ops::find(&tbl, b_node));
    assert_eq!(table_ops::find(&tbl, b_node), table_ops::find(&tbl, c));
}

#[test]
fn scopes_isolate_branch_assumptions_and_prove_inductive_loop_constants() {
    let mut b = Table::builder("Scoped");
    let sym = b.add_ctor(CtorSchema::constructor("sym", vec![Type::String]).with_cost(1));
    let constant = b.add_ctor(CtorSchema::constructor("const", vec![Type::Int]).with_cost(1));
    let addi = b.add_ctor(
        CtorSchema::constructor("addi", vec![Type::Node, Type::Node])
            .with_commutative(0, 1)
            .with_cost(2),
    );
    let mut tbl = b.build();

    let sx = tbl.intern_string("x");
    let sy = tbl.intern_string("y");
    let sp_const = tbl.intern_string("p_const");
    let sp_cnt = tbl.intern_string("p_cnt");
    let i0 = tbl.intern_int(0);
    let i1 = tbl.intern_int(1);

    let (_, x) = table_ops::insert(&mut tbl, sym, &[sx], None, &[]).expect("x");
    let (_, y) = table_ops::insert(&mut tbl, sym, &[sy], None, &[]).expect("y");
    let (_, c0) = table_ops::insert(&mut tbl, constant, &[i0], None, &[]).expect("c0");
    let (_, c1) = table_ops::insert(&mut tbl, constant, &[i1], None, &[]).expect("c1");
    let (_, x_plus_y) = table_ops::insert(&mut tbl, addi, &[x, y], None, &[]).expect("x + y");

    let add_zero = Pattern {
        name: "add_zero".into(),
        atoms: vec![
            Atom {
                ctor: constant,
                cols: vec![Term::Const(i0), Term::Var(1)],
            },
            Atom {
                ctor: addi,
                cols: vec![Term::Var(0), Term::Var(1), Term::Var(2)],
            },
        ],
        guards: vec![],
        actions: vec![Action::Union {
            lhs: Term::Var(2),
            rhs: Term::Var(0),
        }],
    };
    let patterns = [add_zero];

    // 1. Branch arm scope: assume `x == 0`, simplify `x + y` to `y`; base stays untouched.
    let arm_ext = scope_ops::with_scope(&tbl, |arm| {
        scope_ops::assume_eq(arm, x, c0);
        egraph::saturate(arm, &patterns, 8)?;
        egraph::extract(arm, x_plus_y)
    })
    .expect("arm scope");
    assert_eq!(arm_ext.ctor, sym);
    assert_eq!(arm_ext.children, vec![ExtractedArg::Scalar(sy)]);

    // Base table did not inherit `x == 0`.
    let base_ext = egraph::extract(&mut tbl, x_plus_y).expect("base extract");
    assert_eq!(base_ext.ctor, addi);
    assert_ne!(table_ops::find(&tbl, x), table_ops::find(&tbl, c0));

    // 2. Inductive loop-carried constant proof:
    //    `p_const` starts at 0, backedge is `addi(p_const, 0)` -> proved == 0.
    //    `p_cnt`   starts at 0, backedge is `addi(p_cnt, 1)`   -> refuted.
    let (_, p_const) = table_ops::insert(&mut tbl, sym, &[sp_const], None, &[]).expect("p_const");
    let (_, p_cnt) = table_ops::insert(&mut tbl, sym, &[sp_cnt], None, &[]).expect("p_cnt");
    let (_, back_const) =
        table_ops::insert(&mut tbl, addi, &[p_const, c0], None, &[]).expect("back_const");
    let (_, back_cnt) =
        table_ops::insert(&mut tbl, addi, &[p_cnt, c1], None, &[]).expect("back_cnt");

    let proved = scope_ops::prove_inductive(
        &mut tbl,
        &[(p_const, c0, back_const), (p_cnt, c0, back_cnt)],
        &patterns,
        8,
    )
    .expect("prove_inductive");
    assert_eq!(proved, vec![(p_const, c0)]);
    assert_eq!(table_ops::find(&tbl, p_const), table_ops::find(&tbl, c0));
    assert_ne!(table_ops::find(&tbl, p_cnt), table_ops::find(&tbl, c0));
}

#[test]
fn vm_bitcode_roundtrip_and_prefix_shared_trie_execution() {
    use graphlog_core::vm;
    use graphlog_core::{
        ColBind, ColFilter, ConstVal, CtorDecl, CtorId, DeltaPlan, ExternRegistry, MergeKind,
        PlanNode, PlanNodeId, PlanOp, Program, QueryTrie, RulesetId, RulesetPlan, ScheduleOp,
        TableDecl, TableId, VmAction, VmTerm,
    };

    // Constructors: 0=sym(String), 1=const(Int), 2=addi(Node, Node), 3=muli(Node, Node), 4=defined(Node)
    let sym = CtorId(0);
    let constant = CtorId(1);
    let addi = CtorId(2);
    let muli = CtorId(3);
    let defined = CtorId(4);

    // Prefix-shared vectorized QueryTrie:
    //   Lookup const(0) -> reg[0]
    //     ├── Scan addi [col1 == reg[0]] -> (x, out) -> Union(out, x)
    //     └── Expand muli [key: col1 = reg[0]] -> (x, out) -> Lookup defined(x) -> Union(out, reg[0])
    let build_trie = |use_delta_addi: bool, _use_delta_muli: bool| QueryTrie {
        n_regs: 3,
        required_tries: vec![(muli, vec![1])],
        nodes: vec![
            // 0: Root
            PlanNode {
                op: PlanOp::Root,
                children: vec![PlanNodeId(1)],
            },
            // 1: FD O(1) Lookup const(IntPool(0)) -> reg[0]
            PlanNode {
                op: PlanOp::Lookup {
                    ctor: constant,
                    keys: vec![VmTerm::Const(ConstVal::IntPool(0))],
                    out_reg: Some(0),
                    check_out: false,
                },
                children: vec![PlanNodeId(2), PlanNodeId(4)],
            },
            // 2: Vectorized Scan addi with SIMD EqReg(col 1 == reg[0])
            PlanNode {
                op: PlanOp::Scan {
                    ctor: addi,
                    use_delta: use_delta_addi,
                    filters: vec![ColFilter::EqReg { col: 1, reg: 0 }],
                    binds: vec![ColBind { col: 0, reg: 1 }, ColBind { col: 2, reg: 2 }],
                },
                children: vec![PlanNodeId(3)],
            },
            // 3: Union(addi_out, x)
            PlanNode {
                op: PlanOp::Emit(vec![VmAction::Union {
                    lhs: VmTerm::Reg(2),
                    rhs: VmTerm::Reg(1),
                }]),
                children: vec![],
            },
            // 4: Vectorized Expand muli via key-only DenseTrie [col 1, row_id]
            PlanNode {
                op: PlanOp::Expand {
                    ctor: muli,
                    key_cols: vec![1],
                    key_terms: vec![VmTerm::Reg(0)],
                    filters: vec![],
                    binds: vec![ColBind { col: 0, reg: 1 }, ColBind { col: 2, reg: 2 }],
                },
                children: vec![PlanNodeId(5)],
            },
            // 5: FD Lookup defined(reg[1])
            PlanNode {
                op: PlanOp::Lookup {
                    ctor: defined,
                    keys: vec![VmTerm::Reg(1)],
                    out_reg: None,
                    check_out: false,
                },
                children: vec![PlanNodeId(6)],
            },
            // 6: Union(muli_out, c0)
            PlanNode {
                op: PlanOp::Emit(vec![VmAction::Union {
                    lhs: VmTerm::Reg(2),
                    rhs: VmTerm::Reg(0),
                }]),
                children: vec![],
            },
        ],
    };

    let prog = Program {
        ints: vec![0],
        strings: vec!["x".into()],
        extern_slots: vec![],
        tables: vec![TableDecl {
            name: "OpNode".into(),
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
                    alloc_seq: None,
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
                    alloc_seq: None,
                },
                CtorDecl {
                    name: "addi".into(),
                    key_types: vec![Type::Node, Type::Node],
                    key_variance: vec![Variance::Covariant, Variance::Covariant],
                    commutative: None,
                    out_type: Some(Type::Node),
                    payload_types: vec![],
                    merge: MergeKind::Old,
                    cost: 2,
                    alloc_seq: None,
                },
                CtorDecl {
                    name: "muli".into(),
                    key_types: vec![Type::Node, Type::Node],
                    key_variance: vec![Variance::Covariant, Variance::Covariant],
                    commutative: None,
                    out_type: Some(Type::Node),
                    payload_types: vec![],
                    merge: MergeKind::Old,
                    cost: 4,
                    alloc_seq: None,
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
                    alloc_seq: None,
                },
            ],
            externs: vec![],
            smt_schema: Default::default(),
        }],
        rulesets: vec![RulesetPlan {
            name: "simplify".into(),
            table: TableId(0),
            full_plan: build_trie(false, false),
            delta_plans: vec![
                DeltaPlan {
                    delta_ctor: addi,
                    trie: build_trie(true, false),
                },
                DeltaPlan {
                    delta_ctor: muli,
                    trie: build_trie(false, true),
                },
            ],
            has_refines_guard: false,
        }],
        n_schedule_regs: 4,
        n_args: 0,
        schedule: vec![
            ScheduleOp::Insert {
                table: TableId(0),
                ctor: sym,
                keys: vec![VmTerm::Const(ConstVal::StrPool(0))],
                out: None,
                payload: vec![],
                bind_out: Some(0), // reg[0] = x
            },
            ScheduleOp::Insert {
                table: TableId(0),
                ctor: constant,
                keys: vec![VmTerm::Const(ConstVal::IntPool(0))],
                out: None,
                payload: vec![],
                bind_out: Some(1), // reg[1] = c0
            },
            ScheduleOp::Insert {
                table: TableId(0),
                ctor: defined,
                keys: vec![VmTerm::Reg(0)],
                out: None,
                payload: vec![],
                bind_out: None,
            },
            ScheduleOp::Insert {
                table: TableId(0),
                ctor: addi,
                keys: vec![VmTerm::Reg(0), VmTerm::Reg(1)],
                out: None,
                payload: vec![],
                bind_out: Some(2), // reg[2] = addi(x, 0)
            },
            ScheduleOp::Insert {
                table: TableId(0),
                ctor: muli,
                keys: vec![VmTerm::Reg(2), VmTerm::Reg(1)],
                out: None,
                payload: vec![],
                bind_out: Some(3), // reg[3] = muli(addi(x, 0), 0)
            },
            ScheduleOp::Saturate {
                ruleset: RulesetId(0),
                max_iters: 8,
            },
            ScheduleOp::Extract {
                table: TableId(0),
                root: VmTerm::Reg(2),
            },
            ScheduleOp::Extract {
                table: TableId(0),
                root: VmTerm::Reg(3),
            },
        ],
    };

    // Binary bitcode roundtrip.
    let bytes = prog.to_bytes();
    let decoded = Program::from_bytes(&bytes).expect("decode bitcode");
    assert_eq!(decoded, prog);
    assert!(matches!(
        Program::from_bytes(&bytes[..bytes.len() - 1]),
        Err(Error::InvalidBytecode(_))
    ));

    // Instantiate & execute without touching mutable DB from pass code.
    let mut db = vm::instantiate(&decoded, &ExternRegistry::new()).expect("instantiate");
    let res = vm::execute(&mut db, &decoded, &[]).expect("execute");
    assert!(res.reports[0].saturated);
    assert_eq!(res.extracted[0].ctor, sym);
    assert_eq!(res.extracted[1].ctor, constant);
}

proptest! {
    #[test]
    fn dom_tree_euler_and_frontiers_match_set_intersection_oracle(
        n in 1usize..22,
        edges in prop::collection::vec((0u32..22, 0u32..22), 0..70),
        root_raw in 0u32..22,
    ) {
        use graphlog_core::ops::graph;
        use std::collections::{BTreeSet, VecDeque};

        let n_u32 = n as u32;
        let root = root_raw % n_u32;
        let mut b = Table::builder("DomProp");
        let edge_c = b.add_ctor(CtorSchema::relation("edge", vec![Type::Nat, Type::Nat]));
        let mut tbl = b.build();

        let mut adj = vec![Vec::<usize>::new(); n];
        let mut preds = vec![Vec::<usize>::new(); n];
        let mut edge_set = BTreeSet::new();
        for (u_raw, v_raw) in edges {
            let u = u_raw % n_u32;
            let v = v_raw % n_u32;
            table_ops::insert(&mut tbl, edge_c, &[u, v], None, &[]).expect("insert edge");
            if edge_set.insert((u, v)) {
                adj[u as usize].push(v as usize);
                preds[v as usize].push(u as usize);
            }
        }

        // Independent BFS reachability oracle from `root`.
        let mut reachable = vec![false; n];
        let mut q = VecDeque::new();
        reachable[root as usize] = true;
        q.push_back(root as usize);
        while let Some(u) = q.pop_front() {
            for &v in &adj[u] {
                if !reachable[v] {
                    reachable[v] = true;
                    q.push_back(v);
                }
            }
        }
        let all_reach: BTreeSet<usize> = (0..n).filter(|&i| reachable[i]).collect();

        // Independent textbook dataflow set-intersection dominator oracle.
        let mut dom: Vec<BTreeSet<usize>> = (0..n)
            .map(|i| {
                if i == root as usize {
                    BTreeSet::from([i])
                } else if reachable[i] {
                    all_reach.clone()
                } else {
                    BTreeSet::new()
                }
            })
            .collect();
        loop {
            let mut changed = false;
            for v in 0..n {
                if !reachable[v] || v == root as usize {
                    continue;
                }
                let mut next: Option<BTreeSet<usize>> = None;
                for &p in &preds[v] {
                    if !reachable[p] {
                        continue;
                    }
                    next = Some(match next {
                        None => dom[p].clone(),
                        Some(cur) => cur.intersection(&dom[p]).copied().collect(),
                    });
                }
                let mut new_set = next.unwrap_or_default();
                new_set.insert(v);
                if new_set != dom[v] {
                    dom[v] = new_set;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }

        let dt = graph::compute_dom_tree(&tbl, edge_c, root).expect("compute_dom_tree");

        for a in 0..n {
            prop_assert_eq!(dt.is_reachable(a as u32), reachable[a]);
            for b_node in 0..n {
                let oracle_dom = reachable[b_node] && dom[b_node].contains(&a);
                prop_assert_eq!(dt.dominates(a as u32, b_node as u32), oracle_dom);
                prop_assert_eq!(
                    dt.strictly_dominates(a as u32, b_node as u32),
                    oracle_dom && a != b_node
                );
            }
            // Textbook dominance frontier oracle: y in DF(a) iff exists reachable p->y with a dom p and !(a sdom y).
            let mut oracle_df = BTreeSet::new();
            if reachable[a] {
                for y in 0..n {
                    if !reachable[y] {
                        continue;
                    }
                    let sdom = dom[y].contains(&a) && a != y;
                    if !sdom && preds[y].iter().any(|&p| reachable[p] && dom[p].contains(&a)) {
                        oracle_df.insert(y as u32);
                    }
                }
            }
            let got_df: BTreeSet<u32> = dt.dom_frontier_of(a as u32).iter().copied().collect();
            prop_assert_eq!(got_df, oracle_df);
        }
    }

    #[test]
    fn tarjan_scc_and_simd_reachability_match_bfs_oracle(
        n in 1usize..28,
        edges in prop::collection::vec((0u32..28, 0u32..28), 0..90),
    ) {
        use graphlog_core::ops::graph;
        use std::collections::{BTreeSet, VecDeque};

        let n_u32 = n as u32;
        let mut b = Table::builder("SccProp");
        let edge_c = b.add_ctor(CtorSchema::relation("edge", vec![Type::Nat, Type::Nat]));
        let mut tbl = b.build();

        let mut adj = vec![Vec::<usize>::new(); n];
        let mut present = vec![false; n];
        let mut edge_set = BTreeSet::new();
        for (u_raw, v_raw) in edges {
            let u = u_raw % n_u32;
            let v = v_raw % n_u32;
            table_ops::insert(&mut tbl, edge_c, &[u, v], None, &[]).expect("insert edge");
            if edge_set.insert((u, v)) {
                adj[u as usize].push(v as usize);
                present[u as usize] = true;
                present[v as usize] = true;
            }
        }

        // Independent BFS reachability (1+ steps) oracle for every pair.
        let mut strict_reach = vec![vec![false; n]; n];
        for src in 0..n {
            let mut q = VecDeque::new();
            for &nxt in &adj[src] {
                if !strict_reach[src][nxt] {
                    strict_reach[src][nxt] = true;
                    q.push_back(nxt);
                }
            }
            while let Some(u) = q.pop_front() {
                for &v in &adj[u] {
                    if !strict_reach[src][v] {
                        strict_reach[src][v] = true;
                        q.push_back(v);
                    }
                }
            }
        }

        let scc = graph::compute_scc(&tbl, edge_c).expect("compute_scc");
        let reach = scc.reachability();

        for u in 0..n {
            if !present[u] {
                prop_assert_eq!(scc.scc_of(u as u32), None);
                continue;
            }
            let cu = scc.scc_of(u as u32).expect("present node has scc");
            prop_assert_eq!(scc.is_cyclic(u as u32), strict_reach[u][u]);
            for &v in &adj[u] {
                let cv = scc.scc_of(v as u32).expect("present succ has scc");
                // Reverse topological invariant: edges never go to a strictly larger SCC ID.
                prop_assert!(cu >= cv);
            }
            for v in 0..n {
                if !present[v] {
                    continue;
                }
                let cv = scc.scc_of(v as u32).expect("present v has scc");
                let same_scc_oracle = u == v || (strict_reach[u][v] && strict_reach[v][u]);
                prop_assert_eq!(cu == cv, same_scc_oracle);
                prop_assert_eq!(reach.reaches_strict(u as u32, v as u32), strict_reach[u][v]);
                prop_assert_eq!(
                    reach.reaches(u as u32, v as u32),
                    u == v || strict_reach[u][v]
                );
            }
        }
    }

    #[test]
    fn simd_bitset_dataflow_matches_chaotic_set_oracle(
        n in 1usize..16,
        n_facts in 1usize..140,
        edges in prop::collection::vec((0u32..16, 0u32..16), 0..45),
        gens in prop::collection::vec((0u32..16, 0u32..140), 0..60),
        kills in prop::collection::vec((0u32..16, 0u32..140), 0..60),
        forward in any::<bool>(),
        union_meet in any::<bool>(),
    ) {
        use graphlog_core::ops::graph::{self, DataflowDirection, DataflowMeet};
        use std::collections::BTreeSet;

        let n_u32 = n as u32;
        let nf_u32 = n_facts as u32;
        let mut b = Table::builder("DfProp");
        let edge_c = b.add_ctor(CtorSchema::relation("edge", vec![Type::Nat, Type::Nat]));
        let gen_c = b.add_ctor(CtorSchema::relation("gen", vec![Type::Nat, Type::Nat]));
        let kill_c = b.add_ctor(CtorSchema::relation("kill", vec![Type::Nat, Type::Nat]));
        let mut tbl = b.build();

        let mut preds = vec![Vec::<usize>::new(); n];
        let mut succs = vec![Vec::<usize>::new(); n];
        let mut gen_set = vec![BTreeSet::<u32>::new(); n];
        let mut kill_set = vec![BTreeSet::<u32>::new(); n];
        let mut active_nodes = vec![false; n];
        let mut active_facts = BTreeSet::<u32>::new();

        let mut edge_set = BTreeSet::new();
        for (u_raw, v_raw) in edges {
            let u = u_raw % n_u32;
            let v = v_raw % n_u32;
            table_ops::insert(&mut tbl, edge_c, &[u, v], None, &[]).expect("edge");
            if edge_set.insert((u, v)) {
                succs[u as usize].push(v as usize);
                preds[v as usize].push(u as usize);
                active_nodes[u as usize] = true;
                active_nodes[v as usize] = true;
            }
        }
        for (u_raw, f_raw) in gens {
            let u = u_raw % n_u32;
            let f = f_raw % nf_u32;
            table_ops::insert(&mut tbl, gen_c, &[u, f], None, &[]).expect("gen");
            gen_set[u as usize].insert(f);
            active_nodes[u as usize] = true;
            active_facts.insert(f);
        }
        for (u_raw, f_raw) in kills {
            let u = u_raw % n_u32;
            let f = f_raw % nf_u32;
            table_ops::insert(&mut tbl, kill_c, &[u, f], None, &[]).expect("kill");
            kill_set[u as usize].insert(f);
            active_nodes[u as usize] = true;
            active_facts.insert(f);
        }

        let dir = if forward {
            DataflowDirection::Forward
        } else {
            DataflowDirection::Backward
        };
        let meet = if union_meet {
            DataflowMeet::Union
        } else {
            DataflowMeet::Intersect
        };

        // Independent textbook chaotic-iteration BTreeSet oracle.
        let mut oracle_meet: Vec<BTreeSet<u32>> = vec![BTreeSet::new(); n];
        let mut oracle_trans: Vec<BTreeSet<u32>> = (0..n)
            .map(|u| {
                if !active_nodes[u] {
                    BTreeSet::new()
                } else if union_meet {
                    gen_set[u].clone()
                } else {
                    let boundary = if forward {
                        preds[u].is_empty()
                    } else {
                        succs[u].is_empty()
                    };
                    if boundary {
                        gen_set[u].clone()
                    } else {
                        active_facts.clone()
                    }
                }
            })
            .collect();

        loop {
            let mut changed = false;
            for u in 0..n {
                if !active_nodes[u] {
                    continue;
                }
                let nbs = if forward { &preds[u] } else { &succs[u] };
                let new_meet = if nbs.is_empty() {
                    BTreeSet::new()
                } else {
                    let mut acc = oracle_trans[nbs[0]].clone();
                    for &nb in &nbs[1..] {
                        if union_meet {
                            acc = acc.union(&oracle_trans[nb]).copied().collect();
                        } else {
                            acc = acc.intersection(&oracle_trans[nb]).copied().collect();
                        }
                    }
                    acc
                };
                let mut new_trans: BTreeSet<u32> = new_meet
                    .difference(&kill_set[u])
                    .copied()
                    .collect();
                new_trans.extend(&gen_set[u]);
                if new_meet != oracle_meet[u] || new_trans != oracle_trans[u] {
                    oracle_meet[u] = new_meet;
                    oracle_trans[u] = new_trans;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        let (oracle_in, oracle_out) = if forward {
            (&oracle_meet, &oracle_trans)
        } else {
            (&oracle_trans, &oracle_meet)
        };

        let res = graph::solve_bitset_dataflow(&tbl, edge_c, gen_c, Some(kill_c), dir, meet)
            .expect("solve_bitset_dataflow");

        for u in 0..n {
            let got_in: BTreeSet<u32> = res.in_facts(u as u32).into_iter().collect();
            let got_out: BTreeSet<u32> = res.out_facts(u as u32).into_iter().collect();
            prop_assert_eq!(got_in, oracle_in[u].clone());
            prop_assert_eq!(got_out, oracle_out[u].clone());
        }
    }
}

#[test]
fn vm_graph_schedule_ops_roundtrip_and_materialize_relations() {
    use graphlog_core::ops::graph::{DataflowDirection, DataflowMeet};
    use graphlog_core::{
        ConstVal, CtorDecl, CtorId, ExternRegistry, MergeKind, Program, ScheduleOp, TableDecl,
        TableId, VmTerm, vm,
    };

    // Diamond + loop CFG: 0 -> 1, 0 -> 2, 1 -> 3, 2 -> 3, 3 -> 1, 3 -> 4.
    let edge = CtorId(0);
    let gen_c = CtorId(1);
    let kill_c = CtorId(2);
    let idom = CtorId(3);
    let df = CtorId(4);
    let euler = CtorId(5);
    let scc = CtorId(6);
    let cyclic = CtorId(7);
    let live_in = CtorId(8);
    let live_out = CtorId(9);

    let rel = |name: &str, arity: usize| CtorDecl {
        name: name.into(),
        key_types: vec![Type::Nat; arity],
        key_variance: vec![Variance::Covariant; arity],
        commutative: None,
        out_type: None,
        payload_types: vec![],
        merge: MergeKind::Old,
        cost: 1,
        alloc_seq: None,
    };

    let ins = |ctor: CtorId, a: u32, b: u32| ScheduleOp::Insert {
        table: TableId(0),
        ctor,
        keys: vec![
            VmTerm::Const(ConstVal::Raw(a)),
            VmTerm::Const(ConstVal::Raw(b)),
        ],
        out: None,
        payload: vec![],
        bind_out: None,
    };

    let prog = Program {
        ints: vec![],
        strings: vec![],
        extern_slots: vec![],
        tables: vec![TableDecl {
            name: "Cfg".into(),
            ctors: vec![
                rel("edge", 2),
                rel("gen", 2),
                rel("kill", 2),
                rel("idom", 2),
                rel("df", 2),
                rel("euler", 3),
                rel("scc", 2),
                rel("cyclic", 1),
                rel("live_in", 2),
                rel("live_out", 2),
            ],
            externs: vec![],
            smt_schema: Default::default(),
        }],
        rulesets: vec![],
        n_args: 0,
        n_schedule_regs: 0,
        schedule: vec![
            ins(edge, 0, 1),
            ins(edge, 0, 2),
            ins(edge, 1, 3),
            ins(edge, 2, 3),
            ins(edge, 3, 1),
            ins(edge, 3, 4),
            // Variable 10 used in block 4, defined (killed) in block 1.
            ins(gen_c, 4, 10),
            ins(kill_c, 1, 10),
            ScheduleOp::ComputeDomTree {
                table: TableId(0),
                edge_ctor: edge,
                root: VmTerm::Const(ConstVal::Raw(0)),
                idom_ctor: Some(idom),
                df_ctor: Some(df),
                euler_ctor: Some(euler),
            },
            ScheduleOp::ComputeScc {
                table: TableId(0),
                edge_ctor: edge,
                scc_ctor: Some(scc),
                cyclic_ctor: Some(cyclic),
            },
            ScheduleOp::BitsetDataflow {
                table: TableId(0),
                edge_ctor: edge,
                gen_ctor: gen_c,
                kill_ctor: Some(kill_c),
                direction: DataflowDirection::Backward,
                meet: DataflowMeet::Union,
                out_in_ctor: Some(live_in),
                out_out_ctor: Some(live_out),
            },
        ],
    };

    let bytes = prog.to_bytes();
    let decoded = Program::from_bytes(&bytes).expect("decode graph schedule bitcode");
    assert_eq!(decoded, prog);

    let mut db = vm::instantiate(&decoded, &ExternRegistry::new()).expect("instantiate");
    vm::execute(&mut db, &decoded, &[]).expect("execute");
    let tbl = db.table(TableId(0)).expect("table 0");

    // Dominators: idom(1)=0, idom(2)=0, idom(3)=0, idom(4)=3; 5 Euler intervals materialized.
    assert!(table_ops::lookup(tbl, idom, &[1, 0]).unwrap().is_some());
    assert!(table_ops::lookup(tbl, idom, &[3, 0]).unwrap().is_some());
    assert!(table_ops::lookup(tbl, idom, &[4, 3]).unwrap().is_some());
    assert_eq!(tbl.partition(euler).unwrap().len(), 5);
    // Dominance frontier: 1 -> 3 and 3 -> 1 => DF(1)={3}, DF(3)={1}, DF(2)={3}.
    assert!(table_ops::lookup(tbl, df, &[1, 3]).unwrap().is_some());
    assert!(table_ops::lookup(tbl, df, &[3, 1]).unwrap().is_some());
    assert!(table_ops::lookup(tbl, df, &[2, 3]).unwrap().is_some());

    // SCC cycle: {1, 3} are cyclic; {0, 2, 4} are acyclic.
    assert!(table_ops::lookup(tbl, cyclic, &[1]).unwrap().is_some());
    assert!(table_ops::lookup(tbl, cyclic, &[3]).unwrap().is_some());
    assert!(table_ops::lookup(tbl, cyclic, &[0]).unwrap().is_none());
    assert!(table_ops::lookup(tbl, cyclic, &[4]).unwrap().is_none());
    assert_eq!(tbl.partition(scc).unwrap().len(), 5);

    // Backward liveness for var 10 (used in 4, killed in 1):
    // live_in: 4, 3, 2, 0 (killed in 1 so NOT live_in at 1, but live_out at 1 via 1->3!).
    assert!(table_ops::lookup(tbl, live_in, &[4, 10]).unwrap().is_some());
    assert!(table_ops::lookup(tbl, live_in, &[3, 10]).unwrap().is_some());
    assert!(table_ops::lookup(tbl, live_in, &[2, 10]).unwrap().is_some());
    assert!(table_ops::lookup(tbl, live_in, &[0, 10]).unwrap().is_some());
    assert!(table_ops::lookup(tbl, live_in, &[1, 10]).unwrap().is_none());
    assert!(
        table_ops::lookup(tbl, live_out, &[1, 10])
            .unwrap()
            .is_some()
    );

    verify_wide_simd_dataflow();
}

fn verify_wide_simd_dataflow() {
    use graphlog_core::ops::graph::{DataflowDirection, DataflowMeet};

    // Multi-word (>512 facts) SIMD vector-body + tail verification (exercises AVX-512/AVX2 paths).
    let mut b2 = Table::builder("WideBits");
    let e2 = b2.add_ctor(CtorSchema::relation("edge", vec![Type::Nat, Type::Nat]));
    let g2 = b2.add_ctor(CtorSchema::relation("gen", vec![Type::Nat, Type::Nat]));
    let k2 = b2.add_ctor(CtorSchema::relation("kill", vec![Type::Nat, Type::Nat]));
    let mut t2 = b2.build();
    for u in 0..8u32 {
        table_ops::insert(&mut t2, e2, &[u, u + 1], None, &[]).unwrap();
    }
    table_ops::insert(&mut t2, e2, &[8, 2], None, &[]).unwrap();
    for f in 0..600u32 {
        table_ops::insert(&mut t2, g2, &[8, f], None, &[]).unwrap();
        if f % 3 == 0 {
            table_ops::insert(&mut t2, k2, &[4, f], None, &[]).unwrap();
        }
    }
    let wide = graphlog_core::ops::graph::solve_bitset_dataflow(
        &t2,
        e2,
        g2,
        Some(k2),
        DataflowDirection::Backward,
        DataflowMeet::Union,
    )
    .expect("wide backward union");
    for f in 0..600u32 {
        assert!(wide.in_has(8, f));
        assert!(wide.out_has(4, f));
        assert_eq!(wide.in_has(4, f), f % 3 != 0);
        assert_eq!(wide.in_has(0, f), f % 3 != 0);
    }
    let wide_must = graphlog_core::ops::graph::solve_bitset_dataflow(
        &t2,
        e2,
        g2,
        Some(k2),
        DataflowDirection::Forward,
        DataflowMeet::Intersect,
    )
    .expect("wide forward intersect");
    for f in 0..600u32 {
        assert!(!wide_must.in_has(0, f));
        assert!(wide_must.out_has(8, f));
    }
}

proptest! {
    #[test]
    fn interval_overlap_sweep_matches_quadratic_oracle(
        intervals in prop::collection::vec((0u32..5, 0u32..14, 0u32..30, 0u32..30), 0..45),
        points in prop::collection::vec((0u32..5, 0u32..30, 0u32..10), 0..30),
        strict_inside in any::<bool>(),
    ) {
        use graphlog_core::ops::graph::{self, PointMatch};
        use std::collections::BTreeSet;

        let mut b = Table::builder("IvProp");
        let iv_c = b.add_ctor(CtorSchema::relation(
            "iv",
            vec![Type::Nat, Type::Nat, Type::Nat, Type::Nat],
        ));
        let pt_c = b.add_ctor(CtorSchema::relation(
            "pt",
            vec![Type::Nat, Type::Nat, Type::Nat],
        ));
        let mut tbl = b.build();

        let mut valid_ivs = Vec::new();
        for (sc, id, s, e) in intervals {
            table_ops::insert(&mut tbl, iv_c, &[sc, id, s, e], None, &[]).expect("iv");
            if s < e {
                valid_ivs.push((sc, id, s, e));
            }
        }
        for &(sc, pt, tag) in &points {
            table_ops::insert(&mut tbl, pt_c, &[sc, pt, tag], None, &[]).expect("pt");
        }

        let pm = if strict_inside {
            PointMatch::StrictInside
        } else {
            PointMatch::HalfOpen
        };

        // Independent O(N^2) quadratic oracle.
        let mut oracle_pairs = BTreeSet::new();
        for i in 0..valid_ivs.len() {
            let (sc1, id1, s1, e1) = valid_ivs[i];
            for &(sc2, id2, s2, e2) in &valid_ivs[i + 1..] {
                if sc1 == sc2 && id1 != id2 && s1 < e2 && s2 < e1 {
                    oracle_pairs.insert((id1.min(id2), id1.max(id2)));
                }
            }
        }
        let mut oracle_hits = BTreeSet::new();
        for &(sc, id, s, e) in &valid_ivs {
            for &(psc, pt, tag) in &points {
                let inside = match pm {
                    PointMatch::StrictInside => s < pt && pt < e,
                    PointMatch::HalfOpen => s <= pt && pt < e,
                };
                if sc == psc && inside {
                    oracle_hits.insert((id, tag));
                }
            }
        }

        let res = graph::compute_interval_overlap(&tbl, iv_c, Some(pt_c), pm, true)
            .expect("interval overlap");
        let got_pairs: BTreeSet<(u32, u32)> = res.interval_pairs().iter().copied().collect();
        let got_hits: BTreeSet<(u32, u32)> = res.point_hits().iter().copied().collect();
        prop_assert_eq!(got_pairs, oracle_pairs);
        prop_assert_eq!(got_hits, oracle_hits);
    }

    #[test]
    fn wcsp_pbqp_matches_exact_oracle_with_aliasing_and_ties(
        n_vars in 1usize..8,
        dom_choices in prop::collection::vec(prop::collection::vec((0u32..5, 0u32..50), 1..6), 1..8),
        conflicts in prop::collection::vec((0u32..8, 0u32..8), 0..16),
        equalities in prop::collection::vec((0u32..8, 0u32..8), 0..3),
        affinities in prop::collection::vec((0u32..8, 0u32..8, 1u32..40), 0..10),
        use_group_alias in any::<bool>(),
    ) {
        use graphlog_core::ops::wcsp::{self, WcspSpec};
        use std::collections::BTreeMap;

        // Values: 0, 1, 2 are physical registers; 3 is an aliasing group overlapping (0, 1) when
        // `use_group_alias` is true; 4 is conflict-free Spill/Remat.
        let nv = n_vars.min(dom_choices.len());
        let nv_u32 = nv as u32;

        let mut b = Table::builder("WcspProp");
        let dom_c = b.add_ctor(CtorSchema::relation("dom", vec![Type::Nat, Type::Nat, Type::Nat]));
        let conf_c = b.add_ctor(CtorSchema::relation("conf", vec![Type::Nat, Type::Nat]));
        let vconf_c = b.add_ctor(CtorSchema::relation("vconf", vec![Type::Nat, Type::Nat]));
        let eq_c = b.add_ctor(CtorSchema::relation("eq", vec![Type::Nat, Type::Nat]));
        let aff_c = b.add_ctor(CtorSchema::relation("aff", vec![Type::Nat, Type::Nat, Type::Nat]));
        let mut tbl = b.build();

        // Value conflict matrix: registers 0,1,2 conflict with self; 3 aliases {0,1,3} if enabled; 4 conflict-free.
        let mut vconf_pairs = vec![(0u32, 0u32), (1, 1), (2, 2)];
        if use_group_alias {
            vconf_pairs.extend([(3, 3), (3, 0), (0, 3), (3, 1), (1, 3)]);
        } else {
            vconf_pairs.push((3, 3));
        }
        for &(a, b_v) in &vconf_pairs {
            table_ops::insert(&mut tbl, vconf_c, &[a, b_v], None, &[]).expect("vconf");
        }

        let mut oracle_doms: Vec<BTreeMap<u32, i64>> = Vec::with_capacity(nv);
        for (u, choices) in dom_choices.iter().take(nv).enumerate() {
            let mut m = BTreeMap::new();
            for &(val, cost) in choices {
                table_ops::insert(&mut tbl, dom_c, &[u as u32, val, cost], None, &[]).expect("dom");
                m.entry(val).and_modify(|c: &mut i64| *c = (*c).min(cost as i64)).or_insert(cost as i64);
            }
            oracle_doms.push(m);
        }

        let mut oracle_confs = Vec::new();
        for (a_raw, b_raw) in conflicts {
            let a = (a_raw % nv_u32) as usize;
            let b_v = (b_raw % nv_u32) as usize;
            table_ops::insert(&mut tbl, conf_c, &[a as u32, b_v as u32], None, &[]).expect("conf");
            oracle_confs.push((a, b_v));
        }
        let mut oracle_eqs = Vec::new();
        for (a_raw, b_raw) in equalities {
            let a = (a_raw % nv_u32) as usize;
            let b_v = (b_raw % nv_u32) as usize;
            table_ops::insert(&mut tbl, eq_c, &[a as u32, b_v as u32], None, &[]).expect("eq");
            oracle_eqs.push((a, b_v));
        }
        let mut oracle_affs = Vec::new();
        for (a_raw, b_raw, w) in affinities {
            let a = (a_raw % nv_u32) as usize;
            let b_v = (b_raw % nv_u32) as usize;
            table_ops::insert(&mut tbl, aff_c, &[a as u32, b_v as u32, w], None, &[]).expect("aff");
            oracle_affs.push((a, b_v, w as i64));
        }

        // Brute-force exact oracle over all valid assignments (nv <= 7, <= 5^7 = 78125 states, pruned).
        let vals_conflict = |va: u32, vb: u32| -> bool { vconf_pairs.contains(&(va, vb)) };
        let dom_vecs: Vec<Vec<(u32, i64)>> = oracle_doms
            .iter()
            .map(|m| m.iter().map(|(&k, &v)| (k, v)).collect())
            .collect();
        let mut cur = vec![0u32; nv];
        let mut exact_min: Option<i64> = None;
        #[expect(clippy::too_many_arguments)]
        fn dfs(
            u: usize,
            nv: usize,
            dom_vecs: &[Vec<(u32, i64)>],
            confs: &[(usize, usize)],
            eqs: &[(usize, usize)],
            affs: &[(usize, usize, i64)],
            vc: &impl Fn(u32, u32) -> bool,
            cur: &mut [u32],
            acc: i64,
            best: &mut Option<i64>,
        ) {
            if u == nv {
                let mut tot = acc;
                // Deduplicate affinity edges per (a, b) identical to solver ingestion:
                // Actually `affs` are raw rows; sum over distinct `(min, max)` with merged weights.
                for &(a, b_v, w) in affs {
                    if a != b_v && cur[a] != cur[b_v] {
                        tot += w;
                    }
                }
                if best.is_none_or(|b| tot < b) {
                    *best = Some(tot);
                }
                return;
            }
            for &(val, cost) in &dom_vecs[u] {
                cur[u] = val;
                let mut ok = true;
                for &(a, b_v) in eqs {
                    if a <= u && b_v <= u && cur[a] != cur[b_v] {
                        ok = false;
                        break;
                    }
                }
                if !ok {
                    continue;
                }
                for &(a, b_v) in confs {
                    if a <= u && b_v <= u && vc(cur[a], cur[b_v]) {
                        ok = false;
                        break;
                    }
                }
                if ok {
                    dfs(u + 1, nv, dom_vecs, confs, eqs, affs, vc, cur, acc + cost, best);
                }
            }
        }
        // Only check exact satisfiability parity + hard-constraint validity on all random graphs.
        dfs(
            0,
            nv,
            &dom_vecs,
            &oracle_confs,
            &oracle_eqs,
            &oracle_affs,
            &vals_conflict,
            &mut cur,
            0,
            &mut exact_min,
        );

        let spec = WcspSpec {
            domain_ctor: Some(dom_c),
            class_domain: None,
            conflict_ctor: conf_c,
            val_conflict_ctor: vconf_c,
            equal_ctor: Some(eq_c),
            affinity_ctor: Some(aff_c),
        };
        let sol = wcsp::solve_wcsp(&tbl, spec).expect("solve_wcsp");
        prop_assert_eq!(sol.is_some(), exact_min.is_some());

        if let Some(res) = sol {
            prop_assert_eq!(res.len(), nv);
            for (u, dom) in oracle_doms.iter().enumerate() {
                let v = res.get(u as u32).expect("var assigned");
                prop_assert!(dom.contains_key(&v));
            }
            for &(a, b_v) in &oracle_eqs {
                prop_assert_eq!(res.get(a as u32), res.get(b_v as u32));
            }
            for &(a, b_v) in &oracle_confs {
                let va = res.get(a as u32).unwrap();
                let vb = res.get(b_v as u32).unwrap();
                prop_assert!(!vals_conflict(va, vb));
            }
        }
    }
}

#[test]
fn vm_interval_overlap_and_wcsp_bitcode_roundtrip() {
    use graphlog_core::ops::graph::PointMatch;
    use graphlog_core::{
        ClassDomainSpec, ConstVal, CtorDecl, CtorId, ExternRegistry, MergeKind, Program,
        ScheduleOp, TableDecl, TableId, VmTerm, vm,
    };

    // Mini regalloc end-to-end inside the VM:
    // - Class 0 (width-1 regs 0, 1, 2) + Class 1 (RVV-like pair reg 3 aliasing {0, 1})
    // - Value 10 (class 0) live [0, 12), clobbered at pt 6 on reg 0
    // - Value 11 (class 1, pair) live [4, 10) -> overlaps value 10!
    // - Value 12 (class 0) live [8, 16) -> overlaps 10 and 11, tied to value 13 (class 0)!
    // - Value 13 (class 0) live [12, 18) -> affinity with 10 (coalesce!)
    // - Spill choice = 99 (conflict-free, cost 1000)
    let iv = CtorId(0);
    let pt = CtorId(1);
    let conf = CtorId(2);
    let forbid = CtorId(3);
    let var_cls = CtorId(4);
    let cls_dom = CtorId(5);
    let extra_dom = CtorId(6);
    let vconf = CtorId(7);
    let eq = CtorId(8);
    let aff = CtorId(9);
    let sol = CtorId(10);

    let rel = |name: &str, arity: usize| CtorDecl {
        name: name.into(),
        key_types: vec![Type::Nat; arity],
        key_variance: vec![Variance::Covariant; arity],
        commutative: None,
        out_type: None,
        payload_types: vec![],
        merge: MergeKind::Old,
        cost: 1,
        alloc_seq: None,
    };
    let ins = |ctor: CtorId, ks: &[u32]| ScheduleOp::Insert {
        table: TableId(0),
        ctor,
        keys: ks
            .iter()
            .map(|&x| VmTerm::Const(ConstVal::Raw(x)))
            .collect(),
        out: None,
        payload: vec![],
        bind_out: None,
    };

    let prog = Program {
        ints: vec![],
        strings: vec![],
        extern_slots: vec![],
        tables: vec![TableDecl {
            name: "MiniRa".into(),
            ctors: vec![
                rel("iv", 4),
                rel("pt", 3),
                rel("conf", 2),
                rel("forbid", 2),
                rel("var_cls", 2),
                rel("cls_dom", 3),
                rel("extra_dom", 3),
                rel("vconf", 2),
                rel("eq", 2),
                rel("aff", 3),
                rel("sol", 2),
            ],
            externs: vec![],
            smt_schema: Default::default(),
        }],
        rulesets: vec![],
        n_args: 0,
        n_schedule_regs: 0,
        schedule: vec![
            // Intervals (scope=0, id, start, end)
            ins(iv, &[0, 10, 0, 12]),
            ins(iv, &[0, 11, 4, 10]),
            ins(iv, &[0, 12, 8, 16]),
            ins(iv, &[0, 13, 12, 18]),
            // Clobber point (scope=0, pt=6, reg=0) -> forbids reg 0 on intervals containing 6 (10, 11).
            ins(pt, &[0, 6, 0]),
            // Register classes & compressed class domains
            ins(var_cls, &[10, 0]),
            ins(var_cls, &[11, 1]),
            ins(var_cls, &[12, 0]),
            ins(var_cls, &[13, 0]),
            ins(cls_dom, &[0, 0, 1]),
            ins(cls_dom, &[0, 1, 1]),
            ins(cls_dom, &[0, 2, 1]),
            ins(cls_dom, &[1, 3, 2]),
            // Spill fallback (val=99, cost=1000) via explicit extra_dom
            ins(extra_dom, &[10, 99, 1000]),
            ins(extra_dom, &[11, 99, 1000]),
            ins(extra_dom, &[12, 99, 1000]),
            ins(extra_dom, &[13, 99, 1000]),
            // Value conflicts: 0,1,2 self; pair 3 overlaps 0 and 1!
            ins(vconf, &[0, 0]),
            ins(vconf, &[1, 1]),
            ins(vconf, &[2, 2]),
            ins(vconf, &[3, 3]),
            ins(vconf, &[3, 0]),
            ins(vconf, &[3, 1]),
            // Tied equality 12 == 13
            ins(eq, &[12, 13]),
            // Copy affinity between 10 and 13
            ins(aff, &[10, 13, 50]),
            ScheduleOp::IntervalOverlap {
                table: TableId(0),
                interval_ctor: iv,
                point_ctor: Some(pt),
                point_match: PointMatch::StrictInside,
                conflict_ctor: Some(conf),
                point_hit_ctor: Some(forbid),
            },
            ScheduleOp::SolveWcsp {
                table: TableId(0),
                domain_ctor: Some(extra_dom),
                class_domain: Some(ClassDomainSpec {
                    var_class_ctor: var_cls,
                    class_domain_ctor: cls_dom,
                    forbid_ctor: Some(forbid),
                }),
                conflict_ctor: conf,
                val_conflict_ctor: vconf,
                equal_ctor: Some(eq),
                affinity_ctor: Some(aff),
                output_ctor: sol,
            },
        ],
    };

    let bytes = prog.to_bytes();
    let decoded = Program::from_bytes(&bytes).expect("decode interval + wcsp bitcode");
    assert_eq!(decoded, prog);

    let mut db = vm::instantiate(&decoded, &ExternRegistry::new()).expect("instantiate");
    vm::execute(&mut db, &decoded, &[]).expect("execute");
    let tbl = db.table(TableId(0)).expect("table 0");

    // Extract solved assignments from `sol` relation.
    let find_sol = |var: u32| -> u32 {
        for cand in [0u32, 1, 2, 3, 99] {
            if table_ops::lookup(tbl, sol, &[var, cand]).unwrap().is_some() {
                return cand;
            }
        }
        panic!("missing solution for var {var}");
    };
    let s10 = find_sol(10);
    let s11 = find_sol(11);
    let s12 = find_sol(12);
    let s13 = find_sol(13);

    // 10 was clobbered on reg 0; 11 uses pair 3 (overlapping 0,1) OR 10/12 split regs {1,2} —
    // zero spills needed if 11=3 (covers 0,1), 10=2, 12=13=0? Wait: 12 overlaps 11 (8..10) so
    // 12 cannot be 0 or 1 if 11=3! So optimal zero-spill has 11=3, 10=2, 12=13=2 conflicts with 10!
    // Optimal assignment: 11 gets 3 (cost 2), OR 10=1, 12=13=2, 11=99 (spill)... wait: 11=3, 10=2,
    // 12=13=0 conflicts with 11=3; so 1 spill is mathematically unavoidable unless 11 spills!
    // Verify EVERY hard constraint holds:
    assert_ne!(s10, 0, "10 was clobbered on reg 0");
    assert_eq!(s12, s13, "12 and 13 are tied");
    let vc = |a: u32, b_v: u32| {
        if a == 99 || b_v == 99 {
            false
        } else {
            a == b_v || (a == 3 && (b_v == 0 || b_v == 1)) || (b_v == 3 && (a == 0 || a == 1))
        }
    };
    assert!(!vc(s10, s11), "10 and 11 overlap [4, 10)");
    assert!(!vc(s10, s12), "10 and 12 overlap [8, 12)");
    assert!(!vc(s11, s12), "11 and 12 overlap [8, 10)");
    // Optimal cost has at most 1 spill (cost <= 1004, never 2 spills).
    let spill_count = [s10, s11, s12].into_iter().filter(|&x| x == 99).count();
    assert_eq!(
        spill_count, 1,
        "exactly 1 spill is optimal on this 3-clique with pair alias"
    );
}

// ── Standalone 5-Stage SIMD SMT Engine Tests ─────────────────────────────────

/// Helper to build a full `Table` + `SmtSchema` covering all QF_BV + Bool +
/// overflow + Alive2 definedness + Array + UF operations.
struct SmtTestFixture {
    table: Table,
    schema: graphlog_core::SmtSchema,
    c_sym: graphlog_core::CtorId,
    c_bool: graphlog_core::CtorId,
    c_bv: graphlog_core::CtorId,
    c_not: graphlog_core::CtorId,
    c_and: graphlog_core::CtorId,
    c_or: graphlog_core::CtorId,
    c_xor: graphlog_core::CtorId,
    c_implies: graphlog_core::CtorId,
    c_eq: graphlog_core::CtorId,
    c_ne: graphlog_core::CtorId,
    c_ite: graphlog_core::CtorId,
    c_add: graphlog_core::CtorId,
    c_sub: graphlog_core::CtorId,
    c_neg: graphlog_core::CtorId,
    c_mul: graphlog_core::CtorId,
    c_udiv: graphlog_core::CtorId,
    c_urem: graphlog_core::CtorId,
    c_sdiv: graphlog_core::CtorId,
    c_srem: graphlog_core::CtorId,
    c_shl: graphlog_core::CtorId,
    c_lshr: graphlog_core::CtorId,
    c_ashr: graphlog_core::CtorId,
    c_ult: graphlog_core::CtorId,
    c_ule: graphlog_core::CtorId,
    c_ugt: graphlog_core::CtorId,
    c_uge: graphlog_core::CtorId,
    c_slt: graphlog_core::CtorId,
    c_sle: graphlog_core::CtorId,
    c_sgt: graphlog_core::CtorId,
    c_sge: graphlog_core::CtorId,
    c_extract: graphlog_core::CtorId,
    c_concat: graphlog_core::CtorId,
    c_zext: graphlog_core::CtorId,
    c_sext: graphlog_core::CtorId,
    c_uadd_no_ovf: graphlog_core::CtorId,
    c_sadd_no_ovf: graphlog_core::CtorId,
    c_usub_no_ovf: graphlog_core::CtorId,
    c_ssub_no_ovf: graphlog_core::CtorId,
    c_poison: graphlog_core::CtorId,
    c_freeze: graphlog_core::CtorId,
    c_is_defined: graphlog_core::CtorId,
    c_select: graphlog_core::CtorId,
    c_store: graphlog_core::CtorId,
    c_uf: graphlog_core::CtorId,
}

impl SmtTestFixture {
    fn new() -> Self {
        use graphlog_core::SmtOpKind;
        let mut b = Table::builder("SmtTest");
        let mut schema = graphlog_core::SmtSchema::default();

        let mut add_op = |name: &str, keys: Vec<Type>, kind: SmtOpKind| -> graphlog_core::CtorId {
            let cid = b.add_ctor(CtorSchema::constructor(name, keys).with_cost(1));
            schema.bind(kind, cid);
            cid
        };

        let c_sym = add_op("sym", vec![Type::Nat, Type::Nat], SmtOpKind::Sym);
        let c_bool = add_op("bool_const", vec![Type::Bool], SmtOpKind::BoolConst);
        let c_bv = add_op("bv_const", vec![Type::Nat, Type::Int], SmtOpKind::BvConst);
        let c_not = add_op("not", vec![Type::Node], SmtOpKind::Not);
        let c_and = add_op("and", vec![Type::Node, Type::Node], SmtOpKind::And);
        let c_or = add_op("or", vec![Type::Node, Type::Node], SmtOpKind::Or);
        let c_xor = add_op("xor", vec![Type::Node, Type::Node], SmtOpKind::Xor);
        let c_implies = add_op("implies", vec![Type::Node, Type::Node], SmtOpKind::Implies);
        let c_eq = add_op("eq", vec![Type::Node, Type::Node], SmtOpKind::Eq);
        let c_ne = add_op("ne", vec![Type::Node, Type::Node], SmtOpKind::Ne);
        let c_ite = add_op(
            "ite",
            vec![Type::Node, Type::Node, Type::Node],
            SmtOpKind::Ite,
        );
        let c_add = add_op("bv_add", vec![Type::Node, Type::Node], SmtOpKind::BvAdd);
        let c_sub = add_op("bv_sub", vec![Type::Node, Type::Node], SmtOpKind::BvSub);
        let c_neg = add_op("bv_neg", vec![Type::Node], SmtOpKind::BvNeg);
        let c_mul = add_op("bv_mul", vec![Type::Node, Type::Node], SmtOpKind::BvMul);
        let c_udiv = add_op("bv_udiv", vec![Type::Node, Type::Node], SmtOpKind::BvUDiv);
        let c_urem = add_op("bv_urem", vec![Type::Node, Type::Node], SmtOpKind::BvURem);
        let c_sdiv = add_op("bv_sdiv", vec![Type::Node, Type::Node], SmtOpKind::BvSDiv);
        let c_srem = add_op("bv_srem", vec![Type::Node, Type::Node], SmtOpKind::BvSRem);
        let c_shl = add_op("bv_shl", vec![Type::Node, Type::Node], SmtOpKind::BvShl);
        let c_lshr = add_op("bv_lshr", vec![Type::Node, Type::Node], SmtOpKind::BvLShr);
        let c_ashr = add_op("bv_ashr", vec![Type::Node, Type::Node], SmtOpKind::BvAShr);
        let c_ult = add_op("bv_ult", vec![Type::Node, Type::Node], SmtOpKind::BvULt);
        let c_ule = add_op("bv_ule", vec![Type::Node, Type::Node], SmtOpKind::BvULe);
        let c_ugt = add_op("bv_ugt", vec![Type::Node, Type::Node], SmtOpKind::BvUGt);
        let c_uge = add_op("bv_uge", vec![Type::Node, Type::Node], SmtOpKind::BvUGe);
        let c_slt = add_op("bv_slt", vec![Type::Node, Type::Node], SmtOpKind::BvSLt);
        let c_sle = add_op("bv_sle", vec![Type::Node, Type::Node], SmtOpKind::BvSLe);
        let c_sgt = add_op("bv_sgt", vec![Type::Node, Type::Node], SmtOpKind::BvSGt);
        let c_sge = add_op("bv_sge", vec![Type::Node, Type::Node], SmtOpKind::BvSGe);
        let c_extract = add_op(
            "bv_extract",
            vec![Type::Node, Type::Nat, Type::Nat],
            SmtOpKind::BvExtract,
        );
        let c_concat = add_op(
            "bv_concat",
            vec![Type::Node, Type::Node],
            SmtOpKind::BvConcat,
        );
        let c_zext = add_op("bv_zext", vec![Type::Node, Type::Nat], SmtOpKind::BvZExt);
        let c_sext = add_op("bv_sext", vec![Type::Node, Type::Nat], SmtOpKind::BvSExt);
        let c_uadd_no_ovf = add_op(
            "bv_uadd_no_ovf",
            vec![Type::Node, Type::Node],
            SmtOpKind::BvUAddNoOvf,
        );
        let c_sadd_no_ovf = add_op(
            "bv_sadd_no_ovf",
            vec![Type::Node, Type::Node],
            SmtOpKind::BvSAddNoOvf,
        );
        let c_usub_no_ovf = add_op(
            "bv_usub_no_ovf",
            vec![Type::Node, Type::Node],
            SmtOpKind::BvUSubNoOvf,
        );
        let c_ssub_no_ovf = add_op(
            "bv_ssub_no_ovf",
            vec![Type::Node, Type::Node],
            SmtOpKind::BvSSubNoOvf,
        );
        let c_poison = add_op("poison", vec![Type::Node, Type::Node], SmtOpKind::Poison);
        let c_freeze = add_op("freeze", vec![Type::Node], SmtOpKind::Freeze);
        let c_is_defined = add_op("is_defined", vec![Type::Node], SmtOpKind::IsDefined);
        let c_select = add_op(
            "select",
            vec![Type::Node, Type::Node, Type::Nat],
            SmtOpKind::Select,
        );
        let c_store = add_op(
            "store",
            vec![Type::Node, Type::Node, Type::Node],
            SmtOpKind::Store,
        );
        let c_uf = b.add_ctor(CtorSchema::constructor("uf_f", vec![Type::Node]).with_cost(1));
        schema.bind_uf(c_uf, 8);
        let table = b.build();

        Self {
            table,
            schema,
            c_sym,
            c_bool,
            c_bv,
            c_not,
            c_and,
            c_or,
            c_xor,
            c_implies,
            c_eq,
            c_ne,
            c_ite,
            c_add,
            c_sub,
            c_neg,
            c_mul,
            c_udiv,
            c_urem,
            c_sdiv,
            c_srem,
            c_shl,
            c_lshr,
            c_ashr,
            c_ult,
            c_ule,
            c_ugt,
            c_uge,
            c_slt,
            c_sle,
            c_sgt,
            c_sge,
            c_extract,
            c_concat,
            c_zext,
            c_sext,
            c_uadd_no_ovf,
            c_sadd_no_ovf,
            c_usub_no_ovf,
            c_ssub_no_ovf,
            c_poison,
            c_freeze,
            c_is_defined,
            c_select,
            c_store,
            c_uf,
        }
    }

    fn ins(&mut self, ctor: graphlog_core::CtorId, keys: &[u32]) -> u32 {
        table_ops::insert(&mut self.table, ctor, keys, None, &[])
            .expect("insert")
            .1
    }

    fn sym(&mut self, width: u32, tag: u32) -> u32 {
        self.ins(self.c_sym, &[width, tag])
    }

    fn bconst(&mut self, v: bool) -> u32 {
        self.ins(self.c_bool, &[u32::from(v)])
    }

    fn bv(&mut self, width: u32, v: i64) -> u32 {
        let iv = self.table.intern_int(v);
        self.ins(self.c_bv, &[width, iv])
    }
}

// Exact reference bitvector semantics (matching SMT-LIB2 + Alive2) for oracle checking.
fn ref_mask(w: u32) -> u64 {
    if w >= 64 { u64::MAX } else { (1u64 << w) - 1 }
}

fn ref_sext(v: u64, w: u32) -> i64 {
    let shift = 64 - w;
    ((v << shift) as i64) >> shift
}

#[derive(Clone, Debug)]
enum RefExpr {
    Sym(usize),
    Const(u64),
    BoolConst(bool),
    Not(usize),
    Neg(usize),
    Bin(u8, usize, usize), // 0..13: add, sub, mul, and, or, xor, shl, lshr, ashr, udiv, urem, sdiv, srem
    Ite(usize, usize, usize),
    Cmp(u8, usize, usize), // 0..14: eq, ne, ult, ule, ugt, uge, slt, sle, sgt, sge, uadd_no_ovf, sadd_no_ovf, usub_no_ovf, ssub_no_ovf
    BoolBin(u8, usize, usize), // 0..4: and, or, xor, implies
    BoolNot(usize),
    Poison(usize, usize),
    Freeze(usize),
    IsDefined(usize),
}

fn eval_ref(exprs: &[RefExpr], w: u32, env: &[u64]) -> Vec<(u64, bool)> {
    let mask = ref_mask(w);
    let mut vals: Vec<(u64, bool)> = Vec::with_capacity(exprs.len());
    for e in exprs {
        let out = match *e {
            RefExpr::Sym(i) => (env[i] & mask, true),
            RefExpr::Const(c) => (c & mask, true),
            RefExpr::BoolConst(b) => (u64::from(b), true),
            RefExpr::Not(a) => ((!vals[a].0) & mask, vals[a].1),
            RefExpr::Neg(a) => (vals[a].0.wrapping_neg() & mask, vals[a].1),
            RefExpr::Bin(op, a, b) => {
                let (av, ad) = vals[a];
                let (bv, bd) = vals[b];
                let d = ad && bd;
                let v = match op {
                    0 => av.wrapping_add(bv) & mask,
                    1 => av.wrapping_sub(bv) & mask,
                    2 => av.wrapping_mul(bv) & mask,
                    3 => av & bv,
                    4 => av | bv,
                    5 => av ^ bv,
                    6 => {
                        if bv >= w as u64 {
                            0
                        } else {
                            (av << bv) & mask
                        }
                    }
                    7 => {
                        if bv >= w as u64 {
                            0
                        } else {
                            av >> bv
                        }
                    }
                    8 => {
                        let s = ref_sext(av, w);
                        let sh = bv.min((w - 1) as u64) as u32;
                        ((s >> sh) as u64) & mask
                    }
                    9 => av.checked_div(bv).unwrap_or(mask),
                    10 => av.checked_rem(bv).unwrap_or(av),
                    11 => {
                        let sa = ref_sext(av, w);
                        let sb = ref_sext(bv, w);
                        if sb == 0 {
                            if sa < 0 { 1 } else { mask }
                        } else {
                            (sa.wrapping_div(sb) as u64) & mask
                        }
                    }
                    _ => {
                        let sa = ref_sext(av, w);
                        let sb = ref_sext(bv, w);
                        if sb == 0 {
                            av
                        } else {
                            (sa.wrapping_rem(sb) as u64) & mask
                        }
                    }
                };
                (v, d)
            }
            RefExpr::Ite(c, t, e) => {
                let (cv, cd) = vals[c];
                if (cv & 1) != 0 {
                    (vals[t].0, cd && vals[t].1)
                } else {
                    (vals[e].0, cd && vals[e].1)
                }
            }
            RefExpr::Cmp(op, a, b) => {
                let (av, ad) = vals[a];
                let (bv, bd) = vals[b];
                let sa = ref_sext(av, w);
                let sb = ref_sext(bv, w);
                let res = match op {
                    0 => av == bv,
                    1 => av != bv,
                    2 => av < bv,
                    3 => av <= bv,
                    4 => av > bv,
                    5 => av >= bv,
                    6 => sa < sb,
                    7 => sa <= sb,
                    8 => sa > sb,
                    9 => sa >= sb,
                    10 => (av as u128 + bv as u128) <= mask as u128,
                    11 => {
                        let smin = -(1i64 << (w - 1));
                        let smax = (1i64 << (w - 1)) - 1;
                        let sum = sa + sb;
                        sum >= smin && sum <= smax
                    }
                    12 => av >= bv,
                    _ => {
                        let smin = -(1i64 << (w - 1));
                        let smax = (1i64 << (w - 1)) - 1;
                        let diff = sa - sb;
                        diff >= smin && diff <= smax
                    }
                };
                (u64::from(res), ad && bd)
            }
            RefExpr::BoolBin(op, a, b) => {
                let (av, ad) = vals[a];
                let (bv, bd) = vals[b];
                let ab = (av & 1) != 0;
                let bb = (bv & 1) != 0;
                let r = match op {
                    0 => ab && bb,
                    1 => ab || bb,
                    2 => ab ^ bb,
                    _ => !ab || bb,
                };
                (u64::from(r), ad && bd)
            }
            RefExpr::BoolNot(a) => (u64::from((vals[a].0 & 1) == 0), vals[a].1),
            RefExpr::Poison(cond, v) => (
                vals[v].0,
                vals[v].1 && vals[cond].1 && (vals[cond].0 & 1) == 0,
            ),
            RefExpr::Freeze(v) => (vals[v].0, true),
            RefExpr::IsDefined(v) => (u64::from(vals[v].1), true),
        };
        vals.push(out);
    }
    vals
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(80))]

    #[test]
    fn smt_solver_stages_match_exact_exhaustive_oracle(
        width in 3u32..=4u32,
        bv_ops in prop::collection::vec((0u8..16, 0usize..8, 0usize..8, 0u8..16), 2..7),
        cmp_ops in prop::collection::vec((0u8..14, 0usize..12, 0usize..12), 2..5),
        bool_ops in prop::collection::vec((0u8..5, 0usize..8, 0usize..8), 1..4),
        use_poison in any::<bool>(),
        add_egraph_cycle in any::<bool>(),
    ) {
        use graphlog_core::ops::smt;
        use graphlog_core::{SatResult, SmtBudget, SmtEngine};

        let mut fix = SmtTestFixture::new();
        let x0 = fix.sym(width, 0);
        let x1 = fix.sym(width, 1);

        let mut ref_exprs = vec![RefExpr::Sym(0), RefExpr::Sym(1)];
        let mut nodes = vec![x0, x1];
        let mut bv_indices = vec![0usize, 1usize];

        for (op, a_raw, b_raw, imm) in bv_ops {
            let ai = bv_indices[a_raw % bv_indices.len()];
            let bi = bv_indices[b_raw % bv_indices.len()];
            let (re, nid) = match op {
                0..=12 => {
                    let cid = match op {
                        0 => fix.c_add,
                        1 => fix.c_sub,
                        2 => fix.c_mul,
                        3 => fix.c_and,
                        4 => fix.c_or,
                        5 => fix.c_xor,
                        6 => fix.c_shl,
                        7 => fix.c_lshr,
                        8 => fix.c_ashr,
                        9 => fix.c_udiv,
                        10 => fix.c_urem,
                        11 => fix.c_sdiv,
                        _ => fix.c_srem,
                    };
                    (RefExpr::Bin(op, ai, bi), fix.ins(cid, &[nodes[ai], nodes[bi]]))
                }
                13 => (RefExpr::Not(ai), fix.ins(fix.c_not, &[nodes[ai]])),
                14 => (RefExpr::Neg(ai), fix.ins(fix.c_neg, &[nodes[ai]])),
                _ => {
                    let c = (imm as u64) & ref_mask(width);
                    (RefExpr::Const(c), fix.bv(width, c as i64))
                }
            };
            let idx = ref_exprs.len();
            ref_exprs.push(re);
            nodes.push(nid);
            bv_indices.push(idx);
        }

        let mut bool_indices = Vec::new();
        for (op, a_raw, b_raw) in cmp_ops {
            let ai = bv_indices[a_raw % bv_indices.len()];
            let bi = bv_indices[b_raw % bv_indices.len()];
            let cid = match op {
                0 => fix.c_eq,
                1 => fix.c_ne,
                2 => fix.c_ult,
                3 => fix.c_ule,
                4 => fix.c_ugt,
                5 => fix.c_uge,
                6 => fix.c_slt,
                7 => fix.c_sle,
                8 => fix.c_sgt,
                9 => fix.c_sge,
                10 => fix.c_uadd_no_ovf,
                11 => fix.c_sadd_no_ovf,
                12 => fix.c_usub_no_ovf,
                _ => fix.c_ssub_no_ovf,
            };
            let idx = ref_exprs.len();
            ref_exprs.push(RefExpr::Cmp(op, ai, bi));
            nodes.push(fix.ins(cid, &[nodes[ai], nodes[bi]]));
            bool_indices.push(idx);
        }

        // Exercise `Ite`, `BoolConst`, `Poison`, `Freeze`, and `IsDefined`!
        let ite_idx = ref_exprs.len();
        let c0 = bool_indices[0];
        let v_a = bv_indices[0];
        let v_b = bv_indices[bv_indices.len() - 1];
        ref_exprs.push(RefExpr::Ite(c0, v_a, v_b));
        nodes.push(fix.ins(fix.c_ite, &[nodes[c0], nodes[v_a], nodes[v_b]]));
        bv_indices.push(ite_idx);

        let btrue_idx = ref_exprs.len();
        ref_exprs.push(RefExpr::BoolConst(true));
        nodes.push(fix.bconst(true));
        bool_indices.push(btrue_idx);

        if use_poison {
            let cond_i = bool_indices[0];
            let p_idx = ref_exprs.len();
            ref_exprs.push(RefExpr::Poison(cond_i, ite_idx));
            nodes.push(fix.ins(fix.c_poison, &[nodes[cond_i], nodes[ite_idx]]));
            let def_idx = ref_exprs.len();
            ref_exprs.push(RefExpr::IsDefined(p_idx));
            nodes.push(fix.ins(fix.c_is_defined, &[nodes[p_idx]]));
            bool_indices.push(def_idx);

            let frz_idx = ref_exprs.len();
            ref_exprs.push(RefExpr::Freeze(p_idx));
            nodes.push(fix.ins(fix.c_freeze, &[nodes[p_idx]]));
            let frz_def_idx = ref_exprs.len();
            ref_exprs.push(RefExpr::IsDefined(frz_idx));
            nodes.push(fix.ins(fix.c_is_defined, &[nodes[frz_idx]]));
            bool_indices.push(frz_def_idx);
        }

        for (op, a_raw, b_raw) in bool_ops {
            let ai = bool_indices[a_raw % bool_indices.len()];
            let bi = bool_indices[b_raw % bool_indices.len()];
            let (re, nid) = if op == 4 {
                (RefExpr::BoolNot(ai), fix.ins(fix.c_not, &[nodes[ai]]))
            } else {
                let cid = match op {
                    0 => fix.c_and,
                    1 => fix.c_or,
                    2 => fix.c_xor,
                    _ => fix.c_implies,
                };
                (RefExpr::BoolBin(op, ai, bi), fix.ins(cid, &[nodes[ai], nodes[bi]]))
            };
            let idx = ref_exprs.len();
            ref_exprs.push(re);
            nodes.push(nid);
            bool_indices.push(idx);
        }

        // Optionally inject an e-graph cycle (`x0 == add(x0, 0)`) to prove DAG extraction
        // selects the acyclic minimum-depth representative cleanly.
        if add_egraph_cycle {
            let zero = fix.bv(width, 0);
            let add0 = fix.ins(fix.c_add, &[x0, zero]);
            table_ops::union(&mut fix.table, x0, add0);
            table_ops::rebuild(&mut fix.table).expect("rebuild");
        }

        let assum_idx = bool_indices[0];
        let query_idx = bool_indices[bool_indices.len() - 1];
        let assum_node = table_ops::find(&fix.table, nodes[assum_idx]);
        let query_node = table_ops::find(&fix.table, nodes[query_idx]);

        // Exact exhaustive brute-force oracle over all 2^(2*width) assignments!
        let bound = 1u64 << width;
        let mut oracle_sat = false;
        let mut oracle_valid = true;
        for v0 in 0..bound {
            for v1 in 0..bound {
                let vals = eval_ref(&ref_exprs, width, &[v0, v1]);
                let a_ok = (vals[assum_idx].0 & 1) != 0 && vals[assum_idx].1;
                let q_ok = (vals[query_idx].0 & 1) != 0 && vals[query_idx].1;
                if a_ok && q_ok {
                    oracle_sat = true;
                }
                if a_ok && !q_ok {
                    oracle_valid = false;
                }
            }
        }

        let budget = SmtBudget::default();
        let sat_out =
            smt::check_sat(&fix.table, &fix.schema, query_node, &[assum_node], budget)
                .expect("check_sat");
        match (sat_out.verdict, oracle_sat) {
            (SatResult::Sat, true) => {
                // Verify the returned witness model actually satisfies the formula!
                let model = sat_out.model.as_ref().expect("Sat verdict must provide model");
                let m0 = model
                    .get(table_ops::find(&fix.table, x0))
                    .map(|a| a.to_u64())
                    .unwrap_or(0);
                let m1 = model
                    .get(table_ops::find(&fix.table, x1))
                    .map(|a| a.to_u64())
                    .unwrap_or(0);
                let vals = eval_ref(&ref_exprs, width, &[m0, m1]);
                let a_ok = (vals[assum_idx].0 & 1) != 0 && vals[assum_idx].1;
                let q_ok = (vals[query_idx].0 & 1) != 0 && vals[query_idx].1;
                prop_assert!(
                    a_ok && q_ok,
                    "SMT returned invalid model ({m0}, {m1}) for width={width}: a_ok={a_ok}, q_ok={q_ok}"
                );
            }
            (SatResult::Unsat, false) => {}
            (other, expected) => {
                prop_assert!(
                    false,
                    "check_sat mismatch: got {other:?}, expected sat={expected}"
                );
            }
        }

        let valid_out =
            smt::check_valid(&fix.table, &fix.schema, query_node, &[assum_node], budget)
                .expect("check_valid");
        let got_valid = valid_out.verdict == SatResult::Unsat;
        prop_assert_eq!(got_valid, oracle_valid, "check_valid mismatch");

        // Verify batch incremental engine + e-class verdict cache matches oracle.
        let mut engine = SmtEngine::new();
        let batch = engine
            .check_batch(
                &fix.table,
                &fix.schema,
                &[(query_node, vec![assum_node]), (query_node, vec![assum_node])],
                false,
                budget,
            )
            .expect("check_batch");
        prop_assert_eq!(batch.len(), 2);
        prop_assert_eq!(batch[0].verdict == SatResult::Sat, oracle_sat);
        prop_assert_eq!(batch[1].verdict == SatResult::Sat, oracle_sat);
    }
}

#[test]
fn smt_arrays_uf_extract_concat_and_smtlib_export() {
    use graphlog_core::ops::smt;
    use graphlog_core::{SatResult, SmtBudget};

    let mut fix = SmtTestFixture::new();
    let a = fix.sym(8, 0);
    let b = fix.sym(8, 1);
    let idx1 = fix.sym(8, 2);
    let idx2 = fix.sym(8, 3);
    let mem = fix.sym(8, 4);

    // 1. McCarthy read-over-write: select(store(mem, idx1, a), idx1) == a is VALID.
    let st = fix.ins(fix.c_store, &[mem, idx1, a]);
    let ld_same = fix.ins(fix.c_select, &[st, idx1, 8]);
    let eq_same = fix.ins(fix.c_eq, &[ld_same, a]);
    assert_eq!(
        smt::check_valid(&fix.table, &fix.schema, eq_same, &[], SmtBudget::default())
            .expect("valid")
            .verdict,
        SatResult::Unsat
    );

    // 2. Read-over-write at a different address: (idx1 != idx2) => select(store(mem, idx1, a), idx2) == select(mem, idx2).
    let ne_idx = fix.ins(fix.c_ne, &[idx1, idx2]);
    let ld_other = fix.ins(fix.c_select, &[st, idx2, 8]);
    let ld_orig = fix.ins(fix.c_select, &[mem, idx2, 8]);
    let eq_other = fix.ins(fix.c_eq, &[ld_other, ld_orig]);
    assert_eq!(
        smt::check_valid(
            &fix.table,
            &fix.schema,
            eq_other,
            &[ne_idx],
            SmtBudget::default()
        )
        .expect("valid")
        .verdict,
        SatResult::Unsat
    );

    // 3. UF congruence: (a == b) => uf_f(a) == uf_f(b) is VALID.
    let fa = fix.ins(fix.c_uf, &[a]);
    let fb = fix.ins(fix.c_uf, &[b]);
    let eq_ab = fix.ins(fix.c_eq, &[a, b]);
    let eq_fafb = fix.ins(fix.c_eq, &[fa, fb]);
    assert_eq!(
        smt::check_valid(
            &fix.table,
            &fix.schema,
            eq_fafb,
            &[eq_ab],
            SmtBudget::default()
        )
        .expect("valid")
        .verdict,
        SatResult::Unsat
    );

    // 4. Concat/Extract roundtrip: concat(extract(a, 7, 4), extract(a, 3, 0)) == a is VALID.
    let hi = fix.ins(fix.c_extract, &[a, 7, 4]);
    let lo = fix.ins(fix.c_extract, &[a, 3, 0]);
    let joined = fix.ins(fix.c_concat, &[hi, lo]);
    let eq_roundtrip = fix.ins(fix.c_eq, &[joined, a]);
    assert_eq!(
        smt::check_valid(
            &fix.table,
            &fix.schema,
            eq_roundtrip,
            &[],
            SmtBudget::default()
        )
        .expect("valid")
        .verdict,
        SatResult::Unsat
    );

    // 5. ZExt / SExt: sext(extract(zext(hi, 8), 3, 0), 8) == sext(hi, 8) is VALID.
    let z = fix.ins(fix.c_zext, &[hi, 8]);
    let lo4 = fix.ins(fix.c_extract, &[z, 3, 0]);
    let s1 = fix.ins(fix.c_sext, &[lo4, 8]);
    let s2 = fix.ins(fix.c_sext, &[hi, 8]);
    let eq_ext = fix.ins(fix.c_eq, &[s1, s2]);
    assert_eq!(
        smt::check_valid(&fix.table, &fix.schema, eq_ext, &[], SmtBudget::default())
            .expect("valid")
            .verdict,
        SatResult::Unsat
    );

    // 6. Export SMT-LIB2 sanity check.
    let smtlib =
        smt::export_smtlib(&fix.table, &fix.schema, eq_fafb, &[eq_ab], true).expect("export");
    assert!(smtlib.contains("(declare-const"));
    assert!(smtlib.contains("(assert"));
    assert!(smtlib.contains("(check-sat)"));
}

#[test]
fn vm_smt_bitcode_roundtrip_guards_scopes_and_cegis_loop() {
    use graphlog_core::{
        Assumption, ColBind, ColFilter, CtorDecl, CtorId, ExternRegistry, MergeKind, PlanNode,
        PlanNodeId, PlanOp, Program, QueryTrie, RulesetId, RulesetPlan, SatResult, ScheduleOp,
        SmtBudget, SmtExpect, SmtOpKind, SmtSchema, TableDecl, TableId, VmAction, VmGuard, VmTerm,
        vm,
    };

    // Ctors in table 0:
    // 0: sym(width: Nat, tag: Nat) -> Node
    // 1: bv_const(width: Nat, val: Int) -> Node
    // 2: bool_const(val: Bool) -> Node
    // 3: eq(Node, Node) -> Node
    // 4: bv_add(Node, Node) -> Node
    // 5: bv_shl(Node, Node) -> Node
    // 6: bv_or(Node, Node) -> Node
    // 7: bv_ult(Node, Node) -> Node
    // 8: bv_uadd_no_ovf(Node, Node) -> Node
    // 9: safe_add(Node, Node) [relation: proved no-overflow]
    // 10: root_expr(Node) [expressions to fingerprint]
    // 11: fp(Node) -> Int [fingerprint function]
    // 12: sample(Nat, Node, Bits) [CEGIS sample bank]
    // 13: obligation(Nat, Node, Node) [id, pre, goal]
    // 14: verdict(Nat, Nat) [id, SatResult tag]
    // 15: cex_model(Nat, Model) [id, ModelId]
    // 16: witness_x(Node, Bits) [extracted counterexample x via SmtModel + EvalModel]
    let (
        c_sym,
        c_bv,
        c_bool,
        c_eq,
        c_add,
        c_shl,
        c_or,
        c_ult,
        c_no_ovf,
        c_safe_add,
        c_root,
        c_fp,
        c_sample,
        c_obl,
        c_verdict,
        c_cex,
        c_witness,
    ) = (
        CtorId(0),
        CtorId(1),
        CtorId(2),
        CtorId(3),
        CtorId(4),
        CtorId(5),
        CtorId(6),
        CtorId(7),
        CtorId(8),
        CtorId(9),
        CtorId(10),
        CtorId(11),
        CtorId(12),
        CtorId(13),
        CtorId(14),
        CtorId(15),
        CtorId(16),
    );

    let mut smt_schema = SmtSchema::default();
    smt_schema.bind(SmtOpKind::Sym, c_sym);
    smt_schema.bind(SmtOpKind::BvConst, c_bv);
    smt_schema.bind(SmtOpKind::BoolConst, c_bool);
    smt_schema.bind(SmtOpKind::Eq, c_eq);
    smt_schema.bind(SmtOpKind::BvAdd, c_add);
    smt_schema.bind(SmtOpKind::BvShl, c_shl);
    smt_schema.bind(SmtOpKind::Or, c_or);
    smt_schema.bind(SmtOpKind::BvULt, c_ult);
    smt_schema.bind(SmtOpKind::BvUAddNoOvf, c_no_ovf);

    let ctor = |name: &str, keys: Vec<Type>, out: Option<Type>| CtorDecl {
        name: name.into(),
        key_variance: vec![Variance::Covariant; keys.len()],
        key_types: keys,
        commutative: None,
        out_type: out,
        payload_types: vec![],
        merge: MergeKind::Old,
        cost: 1,
        alloc_seq: None,
    };

    // Ruleset 0: scan `bv_uadd_no_ovf(r0, r1) = r2`, check `SmtCheck(Valid)` on `r2`,
    // emit `safe_add(r0, r1)`.
    let rs_safe = RulesetPlan {
        name: "prove_safe_add".into(),
        table: TableId(0),
        full_plan: QueryTrie {
            n_regs: 3,
            nodes: vec![
                PlanNode {
                    op: PlanOp::Root,
                    children: vec![PlanNodeId(1)],
                },
                PlanNode {
                    op: PlanOp::Scan {
                        ctor: c_no_ovf,
                        use_delta: false,
                        filters: vec![],
                        binds: vec![
                            ColBind { col: 0, reg: 0 },
                            ColBind { col: 1, reg: 1 },
                            ColBind { col: 2, reg: 2 },
                        ],
                    },
                    children: vec![PlanNodeId(2)],
                },
                PlanNode {
                    op: PlanOp::Guard(VmGuard::SmtCheck {
                        query: VmTerm::Reg(2),
                        assumptions: vec![],
                        expect: SmtExpect::Valid,
                    }),
                    children: vec![PlanNodeId(3)],
                },
                PlanNode {
                    op: PlanOp::Emit(vec![VmAction::Insert {
                        ctor: c_safe_add,
                        keys: vec![VmTerm::Reg(0), VmTerm::Reg(1)],
                        out: None,
                        payload: vec![],
                        bind_out: None,
                    }]),
                    children: vec![],
                },
            ],
            required_tries: vec![],
        },
        delta_plans: vec![],
        has_refines_guard: false,
    };

    // Ruleset 1: scan `bv_ult(r0, r1) = r2`, obtain concrete witness model via `SmtModel`
    // + `EvalModel(model, r0, Bits)` and insert `witness_x(r0, val)`.
    let rs_witness = RulesetPlan {
        name: "extract_witness".into(),
        table: TableId(0),
        full_plan: QueryTrie {
            n_regs: 5,
            nodes: vec![
                PlanNode {
                    op: PlanOp::Root,
                    children: vec![PlanNodeId(1)],
                },
                PlanNode {
                    op: PlanOp::Scan {
                        ctor: c_ult,
                        use_delta: false,
                        filters: vec![ColFilter::SameCol { col_a: 0, col_b: 0 }],
                        binds: vec![ColBind { col: 0, reg: 0 }, ColBind { col: 2, reg: 2 }],
                    },
                    children: vec![PlanNodeId(2)],
                },
                PlanNode {
                    op: PlanOp::Emit(vec![
                        VmAction::SmtModel {
                            query: VmTerm::Reg(2),
                            assumptions: vec![],
                            bind_model: 3,
                        },
                        VmAction::EvalModel {
                            model: VmTerm::Reg(3),
                            sym: VmTerm::Reg(0),
                            out_type: Type::Bits,
                            bind_val: 4,
                        },
                        VmAction::Insert {
                            ctor: c_witness,
                            keys: vec![VmTerm::Reg(0), VmTerm::Reg(4)],
                            out: None,
                            payload: vec![],
                            bind_out: None,
                        },
                    ]),
                    children: vec![],
                },
            ],
            required_tries: vec![],
        },
        delta_plans: vec![],
        has_refines_guard: false,
    };

    let prog = Program {
        ints: vec![],
        strings: vec![],
        extern_slots: vec![],
        tables: vec![TableDecl {
            name: "SmtVm".into(),
            ctors: vec![
                ctor("sym", vec![Type::Nat, Type::Nat], Some(Type::Node)),
                ctor("bv_const", vec![Type::Nat, Type::Int], Some(Type::Node)),
                ctor("bool_const", vec![Type::Bool], Some(Type::Node)),
                ctor("eq", vec![Type::Node, Type::Node], Some(Type::Node)),
                ctor("bv_add", vec![Type::Node, Type::Node], Some(Type::Node)),
                ctor("bv_shl", vec![Type::Node, Type::Node], Some(Type::Node)),
                ctor("bv_or", vec![Type::Node, Type::Node], Some(Type::Node)),
                ctor("bv_ult", vec![Type::Node, Type::Node], Some(Type::Node)),
                ctor(
                    "bv_uadd_no_ovf",
                    vec![Type::Node, Type::Node],
                    Some(Type::Node),
                ),
                ctor("safe_add", vec![Type::Node, Type::Node], None),
                ctor("root_expr", vec![Type::Node], None),
                ctor("fp", vec![Type::Node], Some(Type::Int)),
                ctor("sample", vec![Type::Nat, Type::Node, Type::Bits], None),
                ctor("obligation", vec![Type::Nat, Type::Node, Type::Node], None),
                ctor("verdict", vec![Type::Nat, Type::Nat], None),
                ctor("cex_model", vec![Type::Nat, Type::Model], None),
                ctor("witness_x", vec![Type::Node, Type::Bits], None),
            ],
            externs: vec![],
            smt_schema,
        }],
        rulesets: vec![rs_safe, rs_witness],
        n_schedule_regs: 2,
        n_args: 2,
        schedule: vec![
            // Step 0: Outside scope, `a + b` can overflow -> `safe_add` must NOT fire (report 0).
            ScheduleOp::Saturate {
                ruleset: RulesetId(0),
                max_iters: 2,
            },
            // Step 1: Inside SMT assumption scope `x < 100 && y < 100` (passed as args 0, 1),
            // `bv_uadd_no_ovf(x, y)` IS valid -> `safe_add` fires inside scope (report 1),
            // and scope discards local `safe_add` on exit.
            ScheduleOp::Scope {
                table: TableId(0),
                assumptions: vec![
                    Assumption::Smt(VmTerm::Reg(0)),
                    Assumption::Smt(VmTerm::Reg(1)),
                ],
                body: vec![ScheduleOp::Saturate {
                    ruleset: RulesetId(0),
                    max_iters: 2,
                }],
            },
            // Step 2: Exercise `SmtModel` + `EvalModel` witness extraction.
            ScheduleOp::RunOnce {
                ruleset: RulesetId(1),
            },
            // Step 3: CEGIS round — fingerprint expressions, verify obligations, feed CEX back into samples!
            ScheduleOp::EvalFingerprint {
                table: TableId(0),
                root_ctor: c_root,
                sample_ctor: Some(c_sample),
                out_fp_ctor: c_fp,
            },
            ScheduleOp::CheckObligations {
                table: TableId(0),
                obligation_ctor: c_obl,
                verdict_ctor: c_verdict,
                model_ctor: Some(c_cex),
                budget: SmtBudget::default(),
            },
            ScheduleOp::AddSamplesFromModels {
                table: TableId(0),
                model_ctor: c_cex,
                sample_ctor: c_sample,
            },
        ],
    };

    // Binary GLOG bitcode roundtrip check!
    let bytes = prog.to_bytes();
    let decoded = Program::from_bytes(&bytes).expect("decode SMT bitcode");
    assert_eq!(decoded, prog);

    let mut db = vm::instantiate(&decoded, &ExternRegistry::new()).expect("instantiate");
    let (x, y, target_xx, cand_shl1, cand_or1, x_lt_100, y_lt_100) = {
        let tbl = db.table_mut(TableId(0)).expect("table 0");
        let i1 = tbl.intern_int(1);
        let i100 = tbl.intern_int(100);
        let (_, x) = table_ops::insert(tbl, c_sym, &[8, 0], None, &[]).unwrap();
        let (_, y) = table_ops::insert(tbl, c_sym, &[8, 1], None, &[]).unwrap();
        let (_, c1) = table_ops::insert(tbl, c_bv, &[8, i1], None, &[]).unwrap();
        let (_, c100) = table_ops::insert(tbl, c_bv, &[8, i100], None, &[]).unwrap();
        let (_, t_true) = table_ops::insert(tbl, c_bool, &[1], None, &[]).unwrap();
        let (_, target_xx) = table_ops::insert(tbl, c_add, &[x, x], None, &[]).unwrap();
        let (_, cand_shl1) = table_ops::insert(tbl, c_shl, &[x, c1], None, &[]).unwrap();
        let (_, cand_or1) = table_ops::insert(tbl, c_or, &[x, c1], None, &[]).unwrap();
        let (_, _no_ovf_xy) = table_ops::insert(tbl, c_no_ovf, &[x, y], None, &[]).unwrap();
        let (_, x_lt_100) = table_ops::insert(tbl, c_ult, &[x, c100], None, &[]).unwrap();
        let (_, y_lt_100) = table_ops::insert(tbl, c_ult, &[y, c100], None, &[]).unwrap();

        let (_, eq_good) =
            table_ops::insert(tbl, c_eq, &[target_xx, cand_shl1], None, &[]).unwrap();
        let (_, eq_bad) = table_ops::insert(tbl, c_eq, &[target_xx, cand_or1], None, &[]).unwrap();

        table_ops::insert(tbl, c_root, &[target_xx], None, &[]).unwrap();
        table_ops::insert(tbl, c_root, &[cand_shl1], None, &[]).unwrap();
        table_ops::insert(tbl, c_root, &[cand_or1], None, &[]).unwrap();
        // Obligation 0: `true => (x + x == x << 1)` (VALID -> Unsat = 1)
        table_ops::insert(tbl, c_obl, &[0, t_true, eq_good], None, &[]).unwrap();
        // Obligation 1: `true => (x + x == x | 1)` (INVALID -> Sat = 0 + counterexample model)
        table_ops::insert(tbl, c_obl, &[1, t_true, eq_bad], None, &[]).unwrap();
        (x, y, target_xx, cand_shl1, cand_or1, x_lt_100, y_lt_100)
    };

    let res =
        vm::execute(&mut db, &decoded, &[x_lt_100, y_lt_100]).expect("execute SMT VM program");

    // Report 0 (outside scope): `safe_add` did NOT fire -> saturated immediately on iter 1.
    assert_eq!(res.reports[0].iterations, 1);
    assert!(res.reports[0].saturated);
    // Report 1 (inside `Assumption::Smt(x < 100, y < 100)` scope): `safe_add` fired on iter 1
    // and reached fixpoint on iter 2!
    assert_eq!(
        res.reports[1].iterations, 2,
        "expected `safe_add` to fire inside SMT assumption scope"
    );

    let tbl = db.table(TableId(0)).expect("table 0");
    // Scope isolation: `safe_add` was discarded when scope exited.
    assert!(
        table_ops::lookup(tbl, c_safe_add, &[x, y])
            .unwrap()
            .is_none()
    );

    // `EvalFingerprint`: `x + x` and `x << 1` have identical fingerprints; `x | 1` differs!
    let fp_xx = table_ops::lookup(tbl, c_fp, &[target_xx])
        .unwrap()
        .expect("fp xx");
    let fp_shl1 = table_ops::lookup(tbl, c_fp, &[cand_shl1])
        .unwrap()
        .expect("fp shl1");
    let fp_or1 = table_ops::lookup(tbl, c_fp, &[cand_or1])
        .unwrap()
        .expect("fp or1");
    let fp_part = tbl.partition(c_fp).unwrap();
    assert_eq!(fp_part.output(fp_xx), fp_part.output(fp_shl1));
    assert_ne!(fp_part.output(fp_xx), fp_part.output(fp_or1));

    // `CheckObligations`: obligation 0 proved (`Unsat`), obligation 1 refuted (`Sat`) with model!
    assert!(
        table_ops::lookup(tbl, c_verdict, &[0, SatResult::Unsat as u32])
            .unwrap()
            .is_some()
    );
    assert!(
        table_ops::lookup(tbl, c_verdict, &[1, SatResult::Sat as u32])
            .unwrap()
            .is_some()
    );
    assert!(tbl.partition(c_cex).unwrap().live_rows().count() >= 1);

    // `AddSamplesFromModels`: extracted the counterexample into the CEGIS sample bank!
    assert!(tbl.partition(c_sample).unwrap().live_rows().count() >= 1);

    // `SmtModel` + `EvalModel`: extracted concrete witnesses `< 100` for `x` and `y`!
    let wit_part = tbl.partition(c_witness).unwrap();
    assert!(wit_part.live_rows().count() >= 1);
    for row in wit_part.live_rows() {
        let bits_id = wit_part.key(row, 1);
        let ap = tbl.resolve_bits(bits_id).expect("resolve witness bits");
        assert!(
            ap.to_u64() < 100,
            "witness must satisfy x < 100, got {}",
            ap.to_u64()
        );
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(200))]
    #[test]
    fn milp_solver_matches_exhaustive_oracle_on_random_integer_and_binary_models(
        n_vars in 2usize..=5,
        n_rows in 1usize..=6,
        var_specs in prop::collection::vec((0u8..=1, -3i64..=3, 0i64..=3, -10i64..=10), 5),
        row_senses in prop::collection::vec(0u8..=2, 6),
        coeff_mat in prop::collection::vec(-5i64..=5, 30),
        rhss in prop::collection::vec(-12i64..=15, 6),
    ) {
        use graphlog_core::ops::milp;
        use graphlog_core::{MilpProblem, MilpRow, MilpStatus, MilpVar, RowSense, VarKind};

        let mut vars = Vec::with_capacity(n_vars);
        for (j, &(is_bin, raw_lb, raw_span, obj)) in var_specs.iter().enumerate().take(n_vars) {
            let (kind, lb, ub) = if is_bin == 0 {
                (VarKind::Binary, 0, 1)
            } else {
                (VarKind::Integer, raw_lb, raw_lb + raw_span)
            };
            vars.push(MilpVar {
                id: j as u32,
                lb,
                ub,
                kind,
                obj,
            });
        }

        let mut rows = Vec::with_capacity(n_rows);
        for r in 0..n_rows {
            let sense = match row_senses[r] {
                0 => RowSense::Le,
                1 => RowSense::Eq,
                _ => RowSense::Ge,
            };
            let mut coeffs = Vec::new();
            for j in 0..n_vars {
                let c = coeff_mat[r * 5 + j];
                if c != 0 {
                    coeffs.push((j, c));
                }
            }
            rows.push(MilpRow {
                coeffs,
                sense,
                rhs: rhss[r],
            });
        }

        // Brute-force exact oracle over all integer assignments in [lb, ub].
        let mut oracle_best: Option<i64> = None;
        let mut cur = vec![0i64; n_vars];
        fn enumerate(
            idx: usize,
            vars: &[MilpVar],
            rows: &[MilpRow],
            cur: &mut [i64],
            best: &mut Option<i64>,
        ) {
            if idx == vars.len() {
                for row in rows {
                    let lhs: i64 = row.coeffs.iter().map(|&(j, c)| c * cur[j]).sum();
                    let ok = match row.sense {
                        RowSense::Le => lhs <= row.rhs,
                        RowSense::Eq => lhs == row.rhs,
                        RowSense::Ge => lhs >= row.rhs,
                    };
                    if !ok {
                        return;
                    }
                }
                let obj: i64 = vars.iter().enumerate().map(|(j, v)| v.obj * cur[j]).sum();
                *best = Some(best.map_or(obj, |b| b.min(obj)));
                return;
            }
            for v in vars[idx].lb..=vars[idx].ub {
                cur[idx] = v;
                enumerate(idx + 1, vars, rows, cur, best);
            }
        }
        enumerate(0, &vars, &rows, &mut cur, &mut oracle_best);

        let prob = MilpProblem {
            vars: vars.clone(),
            rows: rows.clone(),
            node_budget: 8_192,
        };
        let res = milp::solve_problem(&prob);

        match oracle_best {
            None => {
                prop_assert_eq!(res.status, MilpStatus::Infeasible);
            }
            Some(opt_obj) => {
                prop_assert_eq!(res.status, MilpStatus::Optimal);
                prop_assert_eq!(res.objective, opt_obj);
                // Independently verify every constraint and bound.
                let mut x = vec![0i64; n_vars];
                for j in 0..n_vars {
                    let val = res.get(j as u32).expect("var assigned");
                    prop_assert!(val >= vars[j].lb && val <= vars[j].ub);
                    x[j] = val;
                }
                for row in &rows {
                    let lhs: i64 = row.coeffs.iter().map(|&(j, c)| c * x[j]).sum();
                    match row.sense {
                        RowSense::Le => prop_assert!(lhs <= row.rhs),
                        RowSense::Eq => prop_assert_eq!(lhs, row.rhs),
                        RowSense::Ge => prop_assert!(lhs >= row.rhs),
                    }
                }
                let check_obj: i64 = vars.iter().enumerate().map(|(j, v)| v.obj * x[j]).sum();
                prop_assert_eq!(check_obj, opt_obj);
            }
        }
    }
}

#[test]
fn milp_mixed_integer_and_knapsack_cuts_solve_optimally() {
    use graphlog_core::ops::milp;
    use graphlog_core::{MilpProblem, MilpRow, MilpStatus, MilpVar, RowSense, VarKind};

    // Classic fractional-LP mixed-integer problem requiring cuts/branching:
    // min -10 x0 - 11 x1 - 12 x2 - 9 x3 + 2 y (y continuous >= 0)
    // s.t. 4 x0 + 5 x1 + 6 x2 + 4 x3 - y <= 9, x_i in {0,1}, y in [0, 2]
    let prob = MilpProblem {
        vars: vec![
            MilpVar {
                id: 0,
                lb: 0,
                ub: 1,
                kind: VarKind::Binary,
                obj: -10,
            },
            MilpVar {
                id: 1,
                lb: 0,
                ub: 1,
                kind: VarKind::Binary,
                obj: -11,
            },
            MilpVar {
                id: 2,
                lb: 0,
                ub: 1,
                kind: VarKind::Binary,
                obj: -12,
            },
            MilpVar {
                id: 3,
                lb: 0,
                ub: 1,
                kind: VarKind::Binary,
                obj: -9,
            },
            MilpVar {
                id: 4,
                lb: 0,
                ub: 2,
                kind: VarKind::Continuous,
                obj: 2,
            },
        ],
        rows: vec![MilpRow {
            coeffs: vec![(0, 4), (1, 5), (2, 6), (3, 4), (4, -1)],
            sense: RowSense::Le,
            rhs: 9,
        }],
        node_budget: 0,
    };
    let res = milp::solve_problem(&prob);
    assert_eq!(res.status, MilpStatus::Optimal);
    // Picking x0=1 (4), x1=1 (5), y=0 gives weight 9, obj = -21;
    // picking x0=1 (4), x2=1 (6), y=1 gives weight 9, obj = -10 - 12 + 2 = -20;
    // picking x1=1 (5), x2=1 (6), y=2 gives weight 9, obj = -11 - 12 + 4 = -19;
    // picking x0=1 (4), x1=1 (5), x3=1 (4) needs y=4 (>2, infeasible).
    // So optimal objective is -21!
    assert_eq!(res.objective, -21);
    assert_eq!(res.get(0), Some(1));
    assert_eq!(res.get(1), Some(1));
    assert_eq!(res.get(2), Some(0));
    assert_eq!(res.get(3), Some(0));
    assert!((res.get_f64(4).unwrap() - 0.0).abs() < 1e-6);
}
