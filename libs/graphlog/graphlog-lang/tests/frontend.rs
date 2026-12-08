use std::sync::Arc;

use graphlog_core::ops::{egraph, table as table_ops};
use graphlog_core::{
    Action, Atom, ConstVal, CtorDecl, CtorId, ExternRegistry, ExtractedArg, MergeKind, Pattern,
    Program, Table, TableDecl, TableId, Term, Type, Variance, vm,
};
use graphlog_lang::lower::{RawAction, RawAtom, RawRule, RawRuleset, RawTerm};
use graphlog_lang::optimize::{OptStats, optimize_ruleset};
use graphlog_lang::{compile_source, lexer::TokenStream, parser, syntax};
use proptest::prelude::*;

#[test]
fn tir_glog_compiles_optimizes_roundtrips_bitcode_and_executes_on_vm() {
    let source = include_str!("../../examples/tir.glog");

    // 1. Lex + fast flat-arena AST + lossless CST round-trip.
    let stream = TokenStream::from_source(source).expect("tir.glog should lex cleanly");
    let ast = parser::parse(&stream).expect("tir.glog should parse cleanly");
    assert!(ast.root_decls().len() >= 30);

    let mut cache = syntax::SyntaxCache::default();
    let tree = syntax::parse_source(source, &mut cache).expect("lossless CST parse");
    assert_eq!(tree.root().to_string(), source);

    // 2. Elaborate + CIC typecheck + NbE + Oatlog optimization -> VM bitcode.
    let checked = compile_source(source).expect("tir.glog should elaborate and typecheck");
    let (prog, stats) = checked
        .compile_program("run")
        .expect("tir.glog `run` pass should compile to VM bitcode");

    // Verify Oatlog optimizer passes actually fired on `tir.glog`:
    assert!(
        stats.fd_lookups_scheduled > 0,
        "expected O(1) FD hash lookups (Const(0), defined(x)), got {stats:?}"
    );
    assert!(
        stats.cse_inserts_eliminated > 0,
        "expected RHS CSE to eliminate duplicate `constant(0)` in `mul_zero`, got {stats:?}"
    );
    assert!(
        stats.symmetric_variants_deduped > 0,
        "expected invariant-permutation dedup to collapse symmetric `fold_addi`, got {stats:?}"
    );
    assert!(
        stats.shared_trie_nodes > 0,
        "expected prefix-shared QueryTrie nodes across rules sharing `Const(0)`, got {stats:?}"
    );

    // 3. Binary GLOG v1 bitcode roundtrip.
    let bytes = prog.to_bytes();
    let decoded = Program::from_bytes(&bytes).expect("decode GLOG bitcode");
    assert_eq!(decoded, prog);

    // 4. Instantiate Database from bitcode (binding `exec` host externs) & execute on VM!
    let mut externs = ExternRegistry::new();
    externs.register(
        "builtin.constant::exec",
        Arc::new(|_tbl, args| Some(args[0])),
    );
    externs.register(
        "builtin.addi::exec",
        Arc::new(|tbl, args| {
            let a = tbl.resolve_int(args[0])?;
            let b = tbl.resolve_int(args[1])?;
            tbl.lookup_int(a.wrapping_add(b))
        }),
    );
    externs.register(
        "builtin.muli::exec",
        Arc::new(|tbl, args| {
            let a = tbl.resolve_int(args[0])?;
            let b = tbl.resolve_int(args[1])?;
            tbl.lookup_int(a.wrapping_mul(b))
        }),
    );
    externs.register("ptr.load::exec", Arc::new(|_tbl, _args| None));
    externs.register("ptr.store::exec", Arc::new(|_tbl, _args| None));

    let mut db = vm::instantiate(&decoded, &externs).expect("instantiate DB from bitcode");
    let ctor_id = |name: &str| -> CtorId {
        decoded.tables[0]
            .ctors
            .iter()
            .position(|c| c.name == name)
            .map(|i| CtorId(i as u32))
            .unwrap_or_else(|| panic!("missing ctor `{name}`"))
    };
    let c_const = ctor_id("builtin.constant");
    let c_addi = ctor_id("builtin.addi");
    let c_muli = ctor_id("builtin.muli");
    let c_load = ctor_id("ptr.load");
    let c_store = ctor_id("ptr.store");
    let c_proj0 = ctor_id("tuple::proj_0");

    let (x, c0, c2, c5, add_x0, add_23, mul_20, load_val, v_val) = {
        let tbl = db.table_mut(TableId(0)).expect("table 0");
        let i0 = tbl.intern_int(0);
        let i2 = tbl.intern_int(2);
        let i3 = tbl.intern_int(3);
        let i5 = tbl.intern_int(5);
        let no_nsw = tbl.intern_scalar_option(None);

        let x = table_ops::make_node(tbl);
        let p = table_ops::make_node(tbl);
        let m = table_ops::make_node(tbl);
        let v_val = table_ops::make_node(tbl);

        let (_, c0) = table_ops::insert(tbl, c_const, &[i0], None, &[]).expect("c0");
        let (_, c2) = table_ops::insert(tbl, c_const, &[i2], None, &[]).expect("c2");
        let (_, c3) = table_ops::insert(tbl, c_const, &[i3], None, &[]).expect("c3");
        let (_, c5) = table_ops::insert(tbl, c_const, &[i5], None, &[]).expect("c5");

        let (_, add_x0) = table_ops::insert(tbl, c_addi, &[x, c0, no_nsw], None, &[]).expect("a0");
        let (_, add_23) =
            table_ops::insert(tbl, c_addi, &[c2, c3, no_nsw], None, &[]).expect("a23");
        let (_, mul_20) = table_ops::insert(tbl, c_muli, &[c2, c0], None, &[]).expect("m20");
        let (_, st) = table_ops::insert(tbl, c_store, &[v_val, p, m], None, &[]).expect("st");
        let (_, load_stored) = table_ops::insert(tbl, c_load, &[p, st], None, &[]).expect("ld");
        let (_, load_val) =
            table_ops::insert(tbl, c_proj0, &[load_stored], None, &[]).expect("ld.0");
        (x, c0, c2, c5, add_x0, add_23, mul_20, load_val, v_val)
    };

    // Pass manager runs the compiled `run(root)` program with `root = add_23`.
    let res = vm::execute(&mut db, &decoded, &[add_23]).expect("execute tir.glog VM program");
    assert!(res.reports[0].saturated);

    // Extracted root `addi(2, 3)` folded to `constant(5)`!
    let tbl = db.table(TableId(0)).expect("table 0");
    assert_eq!(res.extracted[0].ctor, c_const);
    assert_eq!(
        res.extracted[0].children,
        vec![ExtractedArg::Scalar(tbl.lookup_int(5).expect("5"))]
    );
    // `rule1`: `addi(x, 0, None) == x`
    assert_eq!(table_ops::find(tbl, add_x0), table_ops::find(tbl, x));
    // `fold_addi`: `addi(2, 3, None) == constant(5)`
    assert_eq!(table_ops::find(tbl, add_23), table_ops::find(tbl, c5));
    // `const_defined` + `mul_zero`: `muli(constant(2), constant(0)) == constant(0)`
    assert_eq!(table_ops::find(tbl, mul_20), table_ops::find(tbl, c0));
    // `store_load`: `load(p, store(v, p, m)).0 == v`
    assert_eq!(table_ops::find(tbl, load_val), table_ops::find(tbl, v_val));
    let _ = c2;
}

#[test]
fn proc_macro_compiles_inline_graphlog_to_executable_bitcode() {
    const BITCODE: &[u8] = graphlog_macros::graphlog_bitcode! {
        use std::{String, Nat, Int, Bool, List, Option, Pass, saturate, extract};

        pub enum Expr {
            Const(Int),
            Add(Expr, Expr),
        }

        pub enum Rewrite {
            Forall<A: Set>(A -> Rewrite),
            Uncond<T: Set>(lhs: T, rhs: T),
        }

        pub let add_zero = |x: Expr| Rewrite::Uncond(Expr::Add(x, Expr::Const(0)), x);

        pub fn run(root: Expr) -> Pass<Expr> {
            saturate([add_zero]);
            extract(root)
        }
    };

    let prog = Program::from_bytes(BITCODE).expect("decode macro bitcode");
    let mut db = vm::instantiate(&prog, &ExternRegistry::new()).expect("instantiate");
    let c_const = CtorId(
        prog.tables[0]
            .ctors
            .iter()
            .position(|c| c.name == "Expr::Const")
            .expect("Expr::Const") as u32,
    );
    let c_add = CtorId(
        prog.tables[0]
            .ctors
            .iter()
            .position(|c| c.name == "Expr::Add")
            .expect("Expr::Add") as u32,
    );

    let (c7, root) = {
        let tbl = db.table_mut(TableId(0)).expect("table");
        let i0 = tbl.intern_int(0);
        let i7 = tbl.intern_int(7);
        let (_, c0) = table_ops::insert(tbl, c_const, &[i0], None, &[]).expect("c0");
        let (_, c7) = table_ops::insert(tbl, c_const, &[i7], None, &[]).expect("c7");
        let (_, root) = table_ops::insert(tbl, c_add, &[c7, c0], None, &[]).expect("add");
        (c7, root)
    };

    let res = vm::execute(&mut db, &prog, &[root]).expect("run macro program");
    assert!(res.reports[0].saturated);
    assert_eq!(res.extracted[0].ctor, c_const);
    assert_eq!(
        table_ops::find(db.table(TableId(0)).expect("t"), root),
        table_ops::find(db.table(TableId(0)).expect("t"), c7)
    );
}

#[test]
fn rejects_non_strictly_positive_inductive_and_prop_elim_into_set() {
    let bad_pos = r#"
        pub enum Bad {
            Mk(Bad -> Bad),
        }
    "#;
    let err = compile_source(bad_pos).unwrap_err();
    assert!(
        err.to_string().contains("strictly-positive"),
        "unexpected error: {err}"
    );

    let bad_prop_elim = r#"
        use std::{Int, Bool};
        pub let p(x: Int): Prop;
        pub fn bad(x: Int) -> Bool {
            match p(x) {
                _ => true,
            }
        }
    "#;
    let err2 = compile_source(bad_prop_elim).unwrap_err();
    assert!(
        err2.to_string().contains("Prop"),
        "unexpected error: {err2}"
    );
}

proptest! {
    #[test]
    fn oatlog_optimizer_vm_matches_unoptimized_egraph_saturate_oracle(
        ops in prop::collection::vec((0u8..4, 0usize..10, 0usize..10), 6..28),
    ) {
        let table_decl = TableDecl {
            name: "Arith".into(),
            ctors: vec![
                CtorDecl {
                    name: "sym".into(),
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
                    name: "add".into(),
                    key_types: vec![Type::Node, Type::Node],
                    key_variance: vec![Variance::Covariant, Variance::Covariant],
                    commutative: Some((0, 1)),
                    out_type: Some(Type::Node),
                    payload_types: vec![],
                    merge: MergeKind::Old,
                    cost: 2,
                    alloc_seq: None,
                },
                CtorDecl {
                    name: "sub".into(),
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
                    name: "mul".into(),
                    key_types: vec![Type::Node, Type::Node],
                    key_variance: vec![Variance::Covariant, Variance::Covariant],
                    commutative: Some((0, 1)),
                    out_type: Some(Type::Node),
                    payload_types: vec![],
                    merge: MergeKind::Old,
                    cost: 4,
                    alloc_seq: None,
                },
            ],
            externs: vec![],
            smt_schema: Default::default(),
        };

        let (sym, constant, add, sub, mul) =
            (CtorId(0), CtorId(1), CtorId(2), CtorId(3), CtorId(4));

        // Build identical initial table for both VM and oracle.
        let mut b = Table::builder("Arith");
        for cd in &table_decl.ctors {
            b.add_ctor(cd.to_schema());
        }
        let mut tbl_oracle = b.build();
        let i0 = tbl_oracle.intern_int(0);
        let i1 = tbl_oracle.intern_int(1);
        let (_, c0) = table_ops::insert(&mut tbl_oracle, constant, &[i0], None, &[]).expect("c0");
        let (_, c1) = table_ops::insert(&mut tbl_oracle, constant, &[i1], None, &[]).expect("c1");
        let mut pool = vec![c0, c1];
        for v in 0..4i64 {
            let sv = tbl_oracle.intern_int(100 + v);
            let (_, s) = table_ops::insert(&mut tbl_oracle, sym, &[sv], None, &[]).expect("s");
            pool.push(s);
        }
        for &(kind, a_idx, b_idx) in &ops {
            let a = pool[a_idx % pool.len()];
            let bv = pool[b_idx % pool.len()];
            let (_, id) = match kind {
                0 => table_ops::insert(&mut tbl_oracle, add, &[a, bv], None, &[]).expect("add"),
                1 => table_ops::insert(&mut tbl_oracle, sub, &[a, bv], None, &[]).expect("sub"),
                2 => table_ops::insert(&mut tbl_oracle, mul, &[a, bv], None, &[]).expect("mul"),
                _ => {
                    let (_, s) = table_ops::insert(&mut tbl_oracle, add, &[a, bv], None, &[]).expect("s");
                    table_ops::insert(&mut tbl_oracle, sub, &[s, bv], None, &[]).expect("u")
                }
            };
            pool.push(id);
        }
        let mut tbl_vm = tbl_oracle.clone();

        // Reference unoptimized `graphlog_core::Pattern`s.
        let oracle_patterns = vec![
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

        // Equivalent raw rules compiled via Oatlog optimizer into a prefix-shared `RulesetPlan`.
        let raw_rs = RawRuleset {
            name: "arith".into(),
            table: TableId(0),
            rules: vec![
                RawRule {
                    name: "add_zero".into(),
                    atoms: vec![
                        RawAtom { ctor: constant, cols: vec![RawTerm::Const(ConstVal::IntPool(0)), RawTerm::Var(1)] },
                        RawAtom { ctor: add, cols: vec![RawTerm::Var(0), RawTerm::Var(1), RawTerm::Var(2)] },
                    ],
                    guards: vec![],
                    actions: vec![RawAction::Union { lhs: RawTerm::Var(2), rhs: RawTerm::Var(0) }],
                },
                RawRule {
                    name: "sub_self".into(),
                    atoms: vec![
                        RawAtom { ctor: sub, cols: vec![RawTerm::Var(0), RawTerm::Var(0), RawTerm::Var(1)] },
                        RawAtom { ctor: constant, cols: vec![RawTerm::Const(ConstVal::IntPool(0)), RawTerm::Var(2)] },
                    ],
                    guards: vec![],
                    actions: vec![RawAction::Union { lhs: RawTerm::Var(1), rhs: RawTerm::Var(2) }],
                },
                RawRule {
                    name: "mul_one".into(),
                    atoms: vec![
                        RawAtom { ctor: constant, cols: vec![RawTerm::Const(ConstVal::IntPool(1)), RawTerm::Var(1)] },
                        RawAtom { ctor: mul, cols: vec![RawTerm::Var(0), RawTerm::Var(1), RawTerm::Var(2)] },
                    ],
                    guards: vec![],
                    actions: vec![RawAction::Union { lhs: RawTerm::Var(2), rhs: RawTerm::Var(0) }],
                },
                RawRule {
                    name: "mul_zero".into(),
                    atoms: vec![
                        RawAtom { ctor: constant, cols: vec![RawTerm::Const(ConstVal::IntPool(0)), RawTerm::Var(1)] },
                        RawAtom { ctor: mul, cols: vec![RawTerm::Var(0), RawTerm::Var(1), RawTerm::Var(2)] },
                    ],
                    guards: vec![],
                    actions: vec![RawAction::Union { lhs: RawTerm::Var(2), rhs: RawTerm::Var(1) }],
                },
                RawRule {
                    name: "undo_add".into(),
                    atoms: vec![
                        RawAtom { ctor: add, cols: vec![RawTerm::Var(0), RawTerm::Var(1), RawTerm::Var(2)] },
                        RawAtom { ctor: sub, cols: vec![RawTerm::Var(2), RawTerm::Var(1), RawTerm::Var(3)] },
                    ],
                    guards: vec![],
                    actions: vec![RawAction::Union { lhs: RawTerm::Var(3), rhs: RawTerm::Var(0) }],
                },
            ],
        };

        let mut stats = OptStats::default();
        let rs_plan = optimize_ruleset(&raw_rs, &table_decl, true, &mut stats).expect("optimize");
        let prog = Program {
            ints: vec![0, 1],
            strings: vec![],
            extern_slots: vec![],
            tables: vec![table_decl],
            rulesets: vec![rs_plan],
            n_schedule_regs: 0,
            n_args: 0,
            schedule: vec![],
        };

        let rep_oracle = egraph::saturate(&mut tbl_oracle, &oracle_patterns, 16).expect("oracle");
        let rep_vm = vm::saturate_ruleset(&mut tbl_vm, &prog, &prog.rulesets[0], 16).expect("vm");
        prop_assert_eq!(rep_vm.saturated, rep_oracle.saturated);

        for &id in &pool {
            prop_assert_eq!(table_ops::find(&tbl_vm, id), table_ops::find(&tbl_oracle, id));
        }
        let ext_oracle = egraph::extract_many(&mut tbl_oracle, &pool).expect("ext_oracle");
        let ext_vm = egraph::extract_many(&mut tbl_vm, &pool).expect("ext_vm");
        for (a, b_t) in ext_vm.iter().zip(ext_oracle.iter()) {
            prop_assert_eq!(a.cost, b_t.cost);
        }
    }
}

#[test]
fn std_ops_trait_operators_smt_refinement_late_scheduling_and_stratification() {
    use graphlog_core::{PlanOp, SmtOpKind, VmAction, VmGuard};

    // 1. End-to-end Graphlog program using:
    //    - Rust-style trait operator override on a user-defined record (`impl Add<Vec2> for Vec2`)
    //    - Rust-style trait operators on `std::sem::Expr<Bits<8>>` and `Sym<Bits<8>>` (`+`, `&`, `<<`, `<`, `==`, `&&`, `!`)
    //    - `std::smt::is_valid` guarding an IR refinement rewrite (both bare-var QueryTrie guard and compound formula)
    let src = r#"
        use std::{Nat, Int, Bool, Bits, Pass, saturate};
        use std::ops::Add;
        use std::sem::{
            Expr, Sym, sym, bv_const, bv_uadd_no_ovf, implies,
        };
        use std::smt::is_valid;

        pub type Vec2 {
            x: Int,
            y: Int,
        }

        impl Add<Vec2> for Vec2 {
            type Output = Vec2;
            fn add(self, rhs: Vec2) -> Vec2 {
                Vec2 { x: self.x + rhs.x, y: self.y + rhs.y }
            }
        }

        pub fn add_vecs(a: Vec2, b: Vec2) -> Vec2 {
            a + b
        }

        pub enum Rewrite {
            Forall<A: Set>(A -> Rewrite),
            Uncond<T: Set>(lhs: T, rhs: T),
            Cond<T: Set>(cond: Prop, lhs: T, rhs: T),
            InferCond(cond: Prop, fact: Prop),
        }

        pub let candidate_pair(a: Expr<Bits<8>>, b: Expr<Bits<8>>): Prop;
        pub let proved_comm(a: Expr<Bits<8>>, b: Expr<Bits<8>>): Prop;
        pub let proved_safe_add(a: Expr<Bits<8>>, b: Expr<Bits<8>>): Prop;
        pub let prebuilt_query(p: Expr<Bool>): Prop;
        pub let proved_query(p: Expr<Bool>): Prop;

        // Uses trait-based `+` and `==` directly on `Expr<Bits<8>>`!
        pub let check_comm_add = |a: Expr<Bits<8>>, b: Expr<Bits<8>>|
            Rewrite::InferCond(
                candidate_pair(a, b) && is_valid((a + b) == (b + a)),
                proved_comm(a, b),
            );

        // Uses trait-based `<`, `&&`, and `implies` with `bv_uadd_no_ovf`!
        pub let check_bounded_add = |a: Expr<Bits<8>>, b: Expr<Bits<8>>| {
            let c100 = bv_const::<8>(8, 100);
            Rewrite::InferCond(
                candidate_pair(a, b)
                    && is_valid(implies((a < c100) && (b < c100), bv_uadd_no_ovf(a, b))),
                proved_safe_add(a, b),
            )
        };

        // Bare-variable `is_valid(p)` stays directly in `QueryTrie` as a late `PlanOp::Guard(SmtCheck)`!
        pub let check_prebuilt = |p: Expr<Bool>|
            Rewrite::InferCond(
                prebuilt_query(p) && is_valid(p),
                proved_query(p),
            );

        pub fn run() -> Pass<()> {
            saturate([check_comm_add, check_bounded_add, check_prebuilt])
        }
    "#;

    let checked =
        compile_source(src).expect("program using std::ops + std::sem + std::smt should typecheck");
    let (prog, _stats) = checked
        .compile_program("run")
        .expect("should lower and optimize to VM bitcode");

    // Verify TableDecl::smt_schema was auto-populated from `std::sem::*`!
    assert!(
        !prog.tables[0].smt_schema.is_empty(),
        "expected TableDecl::smt_schema to be populated from std::sem::*"
    );

    // Verify late SMT scheduling:
    //  - every `PlanOp::Guard(SmtCheck)` appears AFTER all relational joins (children only Emit/Guard)
    //  - compound SMT checks are lowered into `PlanOp::Emit([Insert..., VmAction::Guard(SmtCheck), ...])`
    let mut trie_smt_guards = 0usize;
    let mut emit_smt_guards = 0usize;
    for rs in &prog.rulesets {
        for node in &rs.full_plan.nodes {
            match &node.op {
                PlanOp::Guard(VmGuard::SmtCheck { .. }) => {
                    trie_smt_guards += 1;
                    for &child_id in &node.children {
                        let child_op = &rs.full_plan.nodes[child_id.0 as usize].op;
                        assert!(
                            matches!(child_op, PlanOp::Emit(_) | PlanOp::Guard(_)),
                            "expected SmtCheck guard to be scheduled after all joins, found child {child_op:?}"
                        );
                    }
                }
                PlanOp::Emit(actions) => {
                    emit_smt_guards += actions
                        .iter()
                        .filter(|a| matches!(a, VmAction::Guard(VmGuard::SmtCheck { .. })))
                        .count();
                }
                _ => {}
            }
        }
    }
    assert!(
        trie_smt_guards >= 1,
        "expected >= 1 bare-var PlanOp::Guard(SmtCheck), got {trie_smt_guards}"
    );
    assert!(
        emit_smt_guards >= 2,
        "expected >= 2 compound VmAction::Guard(SmtCheck), got {emit_smt_guards}"
    );

    // Binary GLOG bitcode roundtrip.
    let bytes = prog.to_bytes();
    let decoded = Program::from_bytes(&bytes).expect("decode GLOG bitcode");
    assert_eq!(decoded, prog);

    // Execute on VM and verify both SMT-guarded rules proved the facts!
    let mut db = vm::instantiate(&decoded, &ExternRegistry::new()).expect("instantiate VM");
    let ctor_id = |name: &str| -> CtorId {
        decoded.tables[0]
            .ctors
            .iter()
            .position(|c| c.name == name)
            .map(|i| CtorId(i as u32))
            .unwrap_or_else(|| panic!("missing ctor `{name}` in {:?}", decoded.tables[0].ctors))
    };
    let c_sym = decoded.tables[0]
        .smt_schema
        .ctor_of(SmtOpKind::Sym)
        .expect("expected sem.Sym in smt_schema");
    let c_eq = decoded.tables[0]
        .smt_schema
        .ctor_of(SmtOpKind::Eq)
        .expect("expected sem.Eq in smt_schema");
    let c_pair = ctor_id("candidate_pair");
    let c_proved_comm = ctor_id("proved_comm");
    let c_proved_safe = ctor_id("proved_safe_add");
    let c_prebuilt = ctor_id("prebuilt_query");
    let c_proved_q = ctor_id("proved_query");

    let (x, y, refl_x) = {
        let tbl = db.table_mut(TableId(0)).expect("table 0");
        let (_, x) = table_ops::insert(tbl, c_sym, &[8, 0], None, &[]).expect("x");
        let (_, y) = table_ops::insert(tbl, c_sym, &[8, 1], None, &[]).expect("y");
        let (_, refl_x) = table_ops::insert(tbl, c_eq, &[x, x], None, &[]).expect("x == x");
        table_ops::insert(tbl, c_pair, &[x, y], None, &[]).expect("pair");
        table_ops::insert(tbl, c_prebuilt, &[refl_x], None, &[]).expect("prebuilt");
        (x, y, refl_x)
    };

    vm::execute(&mut db, &decoded, &[]).expect("execute SMT frontend program");
    let tbl = db.table(TableId(0)).expect("table 0");
    assert!(
        table_ops::lookup(tbl, c_proved_comm, &[x, y])
            .unwrap()
            .is_some(),
        "expected `is_valid((a + b) == (b + a))` to prove `proved_comm(x, y)`"
    );
    assert!(
        table_ops::lookup(tbl, c_proved_safe, &[x, y])
            .unwrap()
            .is_some(),
        "expected `is_valid(implies(a < 100 && b < 100, bv_uadd_no_ovf(a, b)))` to prove `proved_safe_add(x, y)`"
    );
    assert!(
        table_ops::lookup(tbl, c_proved_q, &[refl_x])
            .unwrap()
            .is_some(),
        "expected bare-var `is_valid(p)` to prove `proved_query(x == x)`"
    );

    // 2. Stratification rejection: `is_sat` over a `Node`-keyed `sym` inside a ruleset
    //    that also performs `Union` (`Rewrite::Cond`) must be rejected at compile time!
    let non_monotone_src = r#"
        use std::{Nat, Bits, Bool, Pass, saturate};
        use std::sem::{Expr, sym};
        use std::smt::is_sat;

        pub enum Ir {
            Leaf(Nat),
            Add(Ir, Ir),
        }

        pub enum Rewrite {
            Forall<A: Set>(A -> Rewrite),
            Cond<T: Set>(cond: Prop, lhs: T, rhs: T),
        }

        pub let bad_rule = |a: Ir, b: Ir| {
            let sa: Expr<Bits<8>> = sym::<Bits<8>, Ir>(8, a);
            let sb: Expr<Bits<8>> = sym::<Bits<8>, Ir>(8, b);
            Rewrite::Cond(is_sat(sa == sb), Ir::Add(a, b), a)
        };

        pub fn run() -> Pass<()> {
            saturate([bad_rule])
        }
    "#;
    let checked_bad = compile_source(non_monotone_src).expect("should typecheck before lowering");
    let err = checked_bad
        .compile_program("run")
        .expect_err("non-monotone is_sat + Union ruleset must fail stratification");
    assert!(
        err.to_string().contains("non-monotone") || err.to_string().contains("stratif"),
        "unexpected stratification error: {err}"
    );
}

#[test]
fn std_graph_interval_overlap_and_wcsp_solve_end_to_end() {
    let src = r#"
        use std::{Nat, Int, Option, Pass};
        use std::graph::{PointMatch, interval_overlap};
        use std::wcsp::{ClassDomain, solve};

        pub let interval(scope: Nat, id: Nat, start: Nat, end: Nat): Prop;
        pub let clobber(scope: Nat, pt: Nat, reg: Nat): Prop;
        pub let conflict(a: Nat, b: Nat): Prop;
        pub let forbid(var: Nat, reg: Nat): Prop;
        pub let var_class(var: Nat, cls: Nat): Prop;
        pub let class_dom(cls: Nat, reg: Nat, cost: Int): Prop;
        pub let extra_dom(var: Nat, reg: Nat, cost: Int): Prop;
        pub let val_conflict(r1: Nat, r2: Nat): Prop;
        pub let tied_eq(a: Nat, b: Nat): Prop;
        pub let affinity(a: Nat, b: Nat, weight: Int): Prop;
        pub let sol(var: Nat, reg: Nat): Prop;

        pub fn regalloc() -> Pass<()> {
            interval_overlap(
                interval,
                Option::Some(clobber),
                PointMatch::StrictInside,
                Option::Some(conflict),
                Option::Some(forbid),
            );
            solve(
                Option::Some(extra_dom),
                Option::Some(ClassDomain::Spec(var_class, class_dom, Option::Some(forbid))),
                conflict,
                val_conflict,
                Option::Some(tied_eq),
                Option::Some(affinity),
                sol,
            )
        }

        pub fn explicit_only() -> Pass<()> {
            interval_overlap(
                interval,
                Option::None,
                PointMatch::HalfOpen,
                Option::Some(conflict),
                Option::None,
            );
            solve(
                Option::Some(extra_dom),
                Option::None,
                conflict,
                val_conflict,
                Option::None,
                Option::None,
                sol,
            )
        }
    "#;

    let checked = compile_source(src).expect("interval_overlap + wcsp::solve should typecheck");

    // 1. Verify explicit-only pass with `Option::None` compiles and validates cleanly.
    let (explicit_prog, _) = checked
        .compile_program("explicit_only")
        .expect("explicit_only should lower and validate");
    assert_eq!(
        Program::from_bytes(&explicit_prog.to_bytes()).expect("decode explicit_only"),
        explicit_prog
    );

    // 2. Compile full class-domain + spill-fallback + clobber + tied + affinity pass.
    let (prog, _) = checked
        .compile_program("regalloc")
        .expect("regalloc should lower and validate");
    let decoded = Program::from_bytes(&prog.to_bytes()).expect("decode regalloc");
    assert_eq!(decoded, prog);

    let ctor_id = |name: &str| -> CtorId {
        decoded.tables[0]
            .ctors
            .iter()
            .position(|c| c.name == name)
            .map(|i| CtorId(i as u32))
            .unwrap_or_else(|| panic!("missing ctor `{name}`"))
    };
    let c_iv = ctor_id("interval");
    let c_pt = ctor_id("clobber");
    let c_var_cls = ctor_id("var_class");
    let c_cls_dom = ctor_id("class_dom");
    let c_extra_dom = ctor_id("extra_dom");
    let c_vconf = ctor_id("val_conflict");
    let c_eq = ctor_id("tied_eq");
    let c_aff = ctor_id("affinity");
    let c_sol = ctor_id("sol");

    let mut db = vm::instantiate(&decoded, &ExternRegistry::new()).expect("instantiate VM");
    {
        let tbl = db.table_mut(TableId(0)).expect("table 0");
        let c1 = tbl.intern_int(1);
        let c2 = tbl.intern_int(2);
        let c50 = tbl.intern_int(50);
        let c1000 = tbl.intern_int(1000);

        // Same 4-var regalloc instance with clobber on reg 0 and aliasing pair reg 3 covering {0, 1}.
        table_ops::insert(tbl, c_iv, &[0, 10, 0, 10], None, &[]).unwrap();
        table_ops::insert(tbl, c_iv, &[0, 11, 4, 12], None, &[]).unwrap();
        table_ops::insert(tbl, c_iv, &[0, 12, 8, 16], None, &[]).unwrap();
        table_ops::insert(tbl, c_iv, &[0, 13, 14, 20], None, &[]).unwrap();
        table_ops::insert(tbl, c_pt, &[0, 3, 0], None, &[]).unwrap();

        table_ops::insert(tbl, c_var_cls, &[10, 0], None, &[]).unwrap();
        table_ops::insert(tbl, c_var_cls, &[11, 1], None, &[]).unwrap();
        table_ops::insert(tbl, c_var_cls, &[12, 0], None, &[]).unwrap();
        table_ops::insert(tbl, c_var_cls, &[13, 0], None, &[]).unwrap();

        table_ops::insert(tbl, c_cls_dom, &[0, 0, c1], None, &[]).unwrap();
        table_ops::insert(tbl, c_cls_dom, &[0, 1, c1], None, &[]).unwrap();
        table_ops::insert(tbl, c_cls_dom, &[0, 2, c1], None, &[]).unwrap();
        table_ops::insert(tbl, c_cls_dom, &[1, 3, c2], None, &[]).unwrap();

        for v in [10u32, 11, 12, 13] {
            table_ops::insert(tbl, c_extra_dom, &[v, 99, c1000], None, &[]).unwrap();
        }
        for &(a, b) in &[(0u32, 0), (1, 1), (2, 2), (3, 3), (3, 0), (3, 1)] {
            table_ops::insert(tbl, c_vconf, &[a, b], None, &[]).unwrap();
        }
        table_ops::insert(tbl, c_eq, &[12, 13], None, &[]).unwrap();
        table_ops::insert(tbl, c_aff, &[10, 13, c50], None, &[]).unwrap();
    }

    vm::execute(&mut db, &decoded, &[]).expect("execute regalloc pass");
    let tbl = db.table(TableId(0)).expect("table 0");
    let find_sol = |var: u32| -> u32 {
        for cand in [0u32, 1, 2, 3, 99] {
            if table_ops::lookup(tbl, c_sol, &[var, cand])
                .unwrap()
                .is_some()
            {
                return cand;
            }
        }
        panic!("missing solution for var {var}");
    };
    let s10 = find_sol(10);
    let s11 = find_sol(11);
    let s12 = find_sol(12);
    let s13 = find_sol(13);

    assert_ne!(s10, 0, "var 10 clobbered on reg 0");
    assert_eq!(s12, s13, "vars 12 and 13 are tied");
    let spills = [s10, s11, s12].into_iter().filter(|&r| r == 99).count();
    assert_eq!(spills, 1, "expected optimal 1-spill solution");
}

#[test]
fn scalar_merge_policies_arith_cmp_and_graph_passes_end_to_end() {
    let src = r#"
        use std::{Nat, Int, Option, Pass, Merge, merge_policy, saturate};
        use std::graph::{Direction, Meet, dom_tree, scc, dataflow};

        pub enum Rewrite {
            InferCond(cond: Prop, fact: Prop),
        }

        pub let item(k: Nat, v: Int): Prop;
        pub let best_min(k: Nat): Int;
        pub let best_max(k: Nat): Int;
        pub let total_sum(k: Nat): Int;
        pub let positive_scaled(k: Nat, v: Int): Prop;
        pub let tag_a(k: Nat): Prop;
        pub let tag_b(k: Nat): Prop;

        pub let edge(u: Nat, v: Nat): Prop;
        pub let idom(n: Nat, p: Nat): Prop;
        pub let scc_id(n: Nat, c: Nat): Prop;
        pub let gen_set(n: Nat, f: Nat): Prop;
        pub let kill_set(n: Nat, f: Nat): Prop;
        pub let live_in(n: Nat, f: Nat): Prop;
        pub let live_out(n: Nat, f: Nat): Prop;

        pub let agg = |k: Nat, v: Int|
            Rewrite::InferCond(
                item(k, v),
                (best_min(k) == v) && (best_max(k) == v) && (total_sum(k) == v),
            );

        pub let scale_pos = |k: Nat, v: Int|
            Rewrite::InferCond(
                item(k, v) && (v > 0),
                positive_scaled(k, v * 2 + 1) && tag_a(k) && tag_b(k),
            );

        pub fn run_all() -> Pass<()> {
            merge_policy(best_min, Merge::Min);
            merge_policy(best_max, Merge::Max);
            merge_policy(total_sum, Merge::Sum);
            saturate([agg, scale_pos]);
            dom_tree(edge, 0, Option::Some(idom), Option::None, Option::None);
            scc(edge, Option::Some(scc_id), Option::None);
            dataflow(
                edge,
                gen_set,
                Option::Some(kill_set),
                Direction::Backward,
                Meet::Union,
                Option::Some(live_in),
                Option::Some(live_out),
            )
        }
    "#;

    let checked = compile_source(src).expect("scalar merge + graph passes should typecheck");
    let (prog, _) = checked
        .compile_program("run_all")
        .expect("run_all should lower and validate");
    let decoded = Program::from_bytes(&prog.to_bytes()).expect("decode run_all");
    assert_eq!(decoded, prog);

    let ctor_id = |name: &str| -> CtorId {
        decoded.tables[0]
            .ctors
            .iter()
            .position(|c| c.name == name)
            .map(|i| CtorId(i as u32))
            .unwrap_or_else(|| panic!("missing ctor `{name}`"))
    };
    let c_item = ctor_id("item");
    let c_min = ctor_id("best_min");
    let c_max = ctor_id("best_max");
    let c_sum = ctor_id("total_sum");
    let c_pos = ctor_id("positive_scaled");
    let c_tag_a = ctor_id("tag_a");
    let c_tag_b = ctor_id("tag_b");
    let c_edge = ctor_id("edge");
    let c_idom = ctor_id("idom");
    let c_scc = ctor_id("scc_id");
    let c_gen = ctor_id("gen_set");
    let c_kill = ctor_id("kill_set");
    let c_live_in = ctor_id("live_in");

    let mut db = vm::instantiate(&decoded, &ExternRegistry::new()).expect("instantiate VM");
    {
        let tbl = db.table_mut(TableId(0)).expect("table 0");
        let neg5 = tbl.intern_int(-5);
        let pos3 = tbl.intern_int(3);
        let pos10 = tbl.intern_int(10);
        table_ops::insert(tbl, c_item, &[1, neg5], None, &[]).unwrap();
        table_ops::insert(tbl, c_item, &[1, pos3], None, &[]).unwrap();
        table_ops::insert(tbl, c_item, &[1, pos10], None, &[]).unwrap();

        // Loop CFG: 0 -> 1 -> 2 -> 1, 2 -> 3
        table_ops::insert(tbl, c_edge, &[0, 1], None, &[]).unwrap();
        table_ops::insert(tbl, c_edge, &[1, 2], None, &[]).unwrap();
        table_ops::insert(tbl, c_edge, &[2, 1], None, &[]).unwrap();
        table_ops::insert(tbl, c_edge, &[2, 3], None, &[]).unwrap();

        // Fact 7 used in block 3, killed in block 1.
        table_ops::insert(tbl, c_gen, &[3, 7], None, &[]).unwrap();
        table_ops::insert(tbl, c_kill, &[1, 7], None, &[]).unwrap();
    }

    vm::execute(&mut db, &decoded, &[]).expect("execute run_all");
    let tbl = db.table(TableId(0)).expect("table 0");

    let read_int_out = |ctor: CtorId, key: u32| -> i64 {
        let row = table_ops::lookup(tbl, ctor, &[key])
            .unwrap()
            .expect("expected row");
        let part = tbl.partition(ctor).unwrap();
        let raw = part.output(row).unwrap();
        tbl.resolve_int(raw).expect("interned int")
    };
    assert_eq!(read_int_out(c_min, 1), -5);
    assert_eq!(read_int_out(c_max, 1), 10);
    assert_eq!(read_int_out(c_sum, 1), 8);

    // positive_scaled should have (1, 7) for 3*2+1 and (1, 21) for 10*2+1, not for -5.
    let v7 = tbl.lookup_int(7).expect("interned 7");
    let v21 = tbl.lookup_int(21).expect("interned 21");
    assert!(table_ops::lookup(tbl, c_pos, &[1, v7]).unwrap().is_some());
    assert!(table_ops::lookup(tbl, c_pos, &[1, v21]).unwrap().is_some());
    assert!(table_ops::lookup(tbl, c_tag_a, &[1]).unwrap().is_some());
    assert!(table_ops::lookup(tbl, c_tag_b, &[1]).unwrap().is_some());

    // Dominator tree: idom(1) = 0, idom(2) = 1, idom(3) = 2
    assert!(table_ops::lookup(tbl, c_idom, &[1, 0]).unwrap().is_some());
    assert!(table_ops::lookup(tbl, c_idom, &[2, 1]).unwrap().is_some());
    assert!(table_ops::lookup(tbl, c_idom, &[3, 2]).unwrap().is_some());

    // SCC: nodes 1 and 2 share an SCC.
    let mut scc1 = None;
    let mut scc2 = None;
    for c in 0..4u32 {
        if table_ops::lookup(tbl, c_scc, &[1, c]).unwrap().is_some() {
            scc1 = Some(c);
        }
        if table_ops::lookup(tbl, c_scc, &[2, c]).unwrap().is_some() {
            scc2 = Some(c);
        }
    }
    assert!(
        scc1.is_some() && scc1 == scc2,
        "1 and 2 must be in same SCC"
    );

    // Backward liveness: 7 is live_in at 3 and 2, killed before live_in at 1.
    assert!(
        table_ops::lookup(tbl, c_live_in, &[3, 7])
            .unwrap()
            .is_some()
    );
    assert!(
        table_ops::lookup(tbl, c_live_in, &[2, 7])
            .unwrap()
            .is_some()
    );
    assert!(
        table_ops::lookup(tbl, c_live_in, &[1, 7])
            .unwrap()
            .is_none()
    );
}

#[test]
fn std_opt_solve_milp_end_to_end_scheduling_dag() {
    let src = r#"
        use std::{Nat, Int, Pass};
        use std::opt::{VarKind, Sense, solve_milp};

        pub let var_spec(v: Nat, lb: Int, ub: Int, kind: VarKind): Prop;
        pub let obj_coeff(v: Nat, c: Int): Prop;
        pub let row_spec(r: Nat, sense: Sense, rhs: Int): Prop;
        pub let mat_coeff(r: Nat, v: Nat, c: Int): Prop;
        pub let sol(v: Nat): Int;

        pub fn schedule_dag() -> Pass<()> {
            solve_milp(var_spec, obj_coeff, row_spec, mat_coeff, 1024, sol)
        }
    "#;

    let checked = compile_source(src).expect("opt::solve_milp pass should typecheck");
    let (prog, _) = checked
        .compile_program("schedule_dag")
        .expect("schedule_dag should lower and validate");
    let decoded = Program::from_bytes(&prog.to_bytes()).expect("decode schedule_dag");
    assert_eq!(decoded, prog);

    let ctor_id = |name: &str| -> CtorId {
        decoded.tables[0]
            .ctors
            .iter()
            .position(|c| c.name == name)
            .map(|i| CtorId(i as u32))
            .unwrap_or_else(|| panic!("missing ctor `{name}`"))
    };
    let c_var = ctor_id("var_spec");
    let c_obj = ctor_id("obj_coeff");
    let c_row = ctor_id("row_spec");
    let c_mat = ctor_id("mat_coeff");
    let c_sol = ctor_id("sol");

    let mut db = vm::instantiate(&decoded, &ExternRegistry::new()).expect("instantiate VM");
    {
        let tbl = db.table_mut(TableId(0)).expect("table 0");
        // Minimize makespan t3 subject to:
        // t0 >= 0, t1 - t0 >= 3, t2 - t0 >= 2, t3 - t1 >= 2, t3 - t2 >= 4.
        // Optimal: t0 = 0, t1 = 3, t2 = 2, t3 = 6.
        let i0 = tbl.intern_int(0);
        let i20 = tbl.intern_int(20);
        let i1 = tbl.intern_int(1);
        let im1 = tbl.intern_int(-1);
        let i2 = tbl.intern_int(2);
        let i3 = tbl.intern_int(3);
        let i4 = tbl.intern_int(4);

        for v in 0..4u32 {
            // VarKind::Integer = 1
            table_ops::insert(tbl, c_var, &[v, i0, i20, 1], None, &[]).unwrap();
        }
        table_ops::insert(tbl, c_obj, &[3, i1], None, &[]).unwrap();

        // Sense::Ge = 2
        table_ops::insert(tbl, c_row, &[0, 2, i3], None, &[]).unwrap();
        table_ops::insert(tbl, c_mat, &[0, 1, i1], None, &[]).unwrap();
        table_ops::insert(tbl, c_mat, &[0, 0, im1], None, &[]).unwrap();

        table_ops::insert(tbl, c_row, &[1, 2, i2], None, &[]).unwrap();
        table_ops::insert(tbl, c_mat, &[1, 2, i1], None, &[]).unwrap();
        table_ops::insert(tbl, c_mat, &[1, 0, im1], None, &[]).unwrap();

        table_ops::insert(tbl, c_row, &[2, 2, i2], None, &[]).unwrap();
        table_ops::insert(tbl, c_mat, &[2, 3, i1], None, &[]).unwrap();
        table_ops::insert(tbl, c_mat, &[2, 1, im1], None, &[]).unwrap();

        table_ops::insert(tbl, c_row, &[3, 2, i4], None, &[]).unwrap();
        table_ops::insert(tbl, c_mat, &[3, 3, i1], None, &[]).unwrap();
        table_ops::insert(tbl, c_mat, &[3, 2, im1], None, &[]).unwrap();
    }

    vm::execute(&mut db, &decoded, &[]).expect("execute schedule_dag");
    let tbl = db.table(TableId(0)).expect("table 0");
    let read_sol = |v: u32| -> i64 {
        let row = table_ops::lookup(tbl, c_sol, &[v])
            .unwrap()
            .expect("sol row");
        let raw = tbl.partition(c_sol).unwrap().output(row).unwrap();
        tbl.resolve_int(raw).unwrap()
    };
    assert_eq!(read_sol(3), 6);
    assert!(read_sol(1) - read_sol(0) >= 3);
    assert!(read_sol(2) - read_sol(0) >= 2);
    assert!(read_sol(3) - read_sol(1) >= 2);
    assert!(read_sol(3) - read_sol(2) >= 4);
}

#[test]
fn delete_and_alloc_seq_mutate_live_table_in_place() {
    let src = r#"
        use std::{Nat, Pass, Merge, merge_policy, alloc_seq, run_once, delete};

        pub enum Rewrite {
            InferCond(cond: Prop, fact: Prop),
        }

        let op_kind(op: Nat): Nat;
        let dead(op: Nat): Prop;
        let fresh_op(anchor: Nat, tag: Nat): Nat;

        let mark_dead = |o: Nat| Rewrite::InferCond(op_kind(o) == 99, dead(o));
        let rewrite_dead = |o: Nat| Rewrite::InferCond(
            dead(o),
            delete(op_kind(o))
                && delete(dead(o))
                && (op_kind(fresh_op(o, 1)) == 42)
                && (op_kind(fresh_op(o, 2)) == 43)
        );

        pub fn run() -> Pass<()> {
            merge_policy(op_kind, Merge::New);
            alloc_seq(fresh_op, 0);
            run_once([mark_dead]);
            run_once([rewrite_dead])
        }
    "#;
    let checked = compile_source(src).expect("typecheck delete + alloc_seq");
    let (prog, _) = checked
        .compile_program("run")
        .expect("lower delete + alloc_seq");
    let bytes = prog.to_bytes();
    let decoded = Program::from_bytes(&bytes).expect("decode bitcode");
    let ctor_id = |name: &str| {
        decoded.tables[0]
            .ctors
            .iter()
            .position(|c| c.name == name)
            .map(|i| CtorId(i as u32))
            .expect(name)
    };
    let c_op_kind = ctor_id("op_kind");
    let c_dead = ctor_id("dead");

    let mut db = vm::instantiate(&decoded, &ExternRegistry::new()).expect("instantiate");
    {
        let tbl = db.table_mut(TableId(0)).unwrap();
        tbl.set_seq(0, 100);
        table_ops::insert(tbl, c_op_kind, &[1], Some(7), &[]).unwrap();
        table_ops::insert(tbl, c_op_kind, &[2], Some(99), &[]).unwrap();
    }
    vm::execute(&mut db, &decoded, &[]).expect("execute");
    let tbl = db.table(TableId(0)).unwrap();
    assert!(table_ops::lookup(tbl, c_op_kind, &[1]).unwrap().is_some());
    assert!(table_ops::lookup(tbl, c_op_kind, &[2]).unwrap().is_none());
    assert_eq!(tbl.partition(c_dead).unwrap().len(), 0);
    assert_eq!(tbl.seq_next(0), 102);
    let r100 = table_ops::lookup(tbl, c_op_kind, &[100]).unwrap().unwrap();
    let r101 = table_ops::lookup(tbl, c_op_kind, &[101]).unwrap().unwrap();
    let mut vals = vec![
        tbl.partition(c_op_kind).unwrap().output(r100).unwrap(),
        tbl.partition(c_op_kind).unwrap().output(r101).unwrap(),
    ];
    vals.sort_unstable();
    assert_eq!(vals, vec![42, 43]);
}
