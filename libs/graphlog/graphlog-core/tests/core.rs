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
