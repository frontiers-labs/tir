use graphlog_core::{
    CtorId, Error, ExternRegistry, ExtractedArg, Program, Table, TableId,
    ops::{egraph, table},
    vm,
};
use graphlog_lang::compile_source;

const TIR: &str = include_str!("../../examples/tir.glog");

fn plan(src: &str) -> Program {
    let (plan, _) = compile_source(src).unwrap().compile_program("run").unwrap();
    Program::from_bytes(&plan.to_bytes()).unwrap()
}

fn ctor(p: &Program, name: &str) -> CtorId {
    CtorId(
        p.tables[0]
            .ctors
            .iter()
            .position(|c| c.name == name)
            .unwrap() as u32,
    )
}

fn keys(table: &Table, id: CtorId) -> Vec<u32> {
    let part = table.partition(id).unwrap();
    part.live_rows().map(|r| part.key(r, 0)).collect()
}

#[test]
fn indexed_relations_and_constructors() {
    let p = plan(
        r#"
        use std::{Nat, Rule, Pass, saturate};
        use std::graph::constructor;
        pub type Vertex<g: Nat>;
        pub enum Bits<w: Nat> { Literal(Nat) }
        pub let constant<w: Nat>(x: Nat): Bits<w>;
        pub let literal_node<w: Nat> = constructor(constant<w>, ("constant", 1, false, false));
        pub let seed(x: Vertex<1>): Prop;
        pub let marked<g: Nat>(x: Vertex<g>): Prop;
        pub let seen<g: Nat>(x: Vertex<g>): Prop;
        pub let good(x: Vertex<1>): Prop;
        pub let other(x: Vertex<2>): Prop;
        pub let numbers(x: Nat): Prop;
        pub let inserted(x: Bits<32>): Prop;
        pub let narrow(x: Nat): Prop;
        pub let wide(x: Nat): Prop;
        pub let start = Rule::Forall(|x: Vertex<1>| Rule::InferCond(seed(x), marked(x)));
        pub let copy = Rule::Forall(|g: Nat| Rule::Forall(|x: Vertex<g>| Rule::InferCond(marked(x), seen(x))));
        pub let keep = Rule::Forall(|x: Vertex<1>| Rule::InferCond(seen(x), good(x)));
        pub let leak = Rule::Forall(|x: Vertex<2>| Rule::InferCond(seen(x), other(x)));
        pub let make = Rule::Forall(|x: Nat| Rule::InferCond(numbers(x), inserted(constant<32>(x))));
        pub let read = Rule::Forall(|x: Nat| Rule::Infer(constant<32>(x), narrow(x)));
        pub let wrong = Rule::Forall(|x: Nat| Rule::Infer(constant<64>(x), wide(x)));
        pub fn run() -> Pass<()> { saturate([start, copy, keep, leak, make, read, wrong]) }
    "#,
    );
    let mut db = vm::instantiate(&p, &ExternRegistry::new()).unwrap();
    let t = db.table_mut(TableId(0)).unwrap();
    for name in ["seed", "numbers"] {
        table::insert(t, ctor(&p, name), &[7], None, &[]).unwrap();
    }
    vm::execute(&mut db, &p, &[]).unwrap();
    let t = db.table(TableId(0)).unwrap();
    for name in ["good", "narrow"] {
        assert_eq!(keys(t, ctor(&p, name)), [7]);
    }
    for name in ["other", "wide"] {
        assert!(keys(t, ctor(&p, name)).is_empty(), "{name}");
    }
}

#[test]
fn tir_folding() {
    let custom = TIR.replace("builtin.addi", "client.combine").replace(
        "bits::add_wrapping(lhs, rhs)",
        "bits::mul_wrapping(lhs, rhs)",
    );
    for (source, name, width, expected) in [
        (TIR, "builtin.addi", 8, 4),
        (TIR, "builtin.addi", 32, 260),
        (&custom, "client.combine", 8, 196),
    ] {
        let p = plan(source);
        let mut db = vm::instantiate(&p, &ExternRegistry::new()).unwrap();
        let t = db.table_mut(TableId(0)).unwrap();
        let constant = ctor(&p, "builtin.constant");
        let mut literal = |n, w| {
            let k = t.intern_int(n);
            table::insert(t, constant, &[k, w], None, &[]).unwrap().1
        };
        let a = literal(250, width);
        let b = literal(10, width);
        let unrelated = literal(expected, 64);
        let flags = t.intern_scalar_option(None);
        let root = table::insert(t, ctor(&p, name), &[a, b, flags, width], None, &[])
            .unwrap()
            .1;
        let result = vm::execute(&mut db, &p, &[root]).unwrap();
        let t = db.table(TableId(0)).unwrap();
        let term = &result.extracted[result.extractions[0].result.clone().unwrap()];
        assert_eq!(term.ctor, constant);
        let [ExtractedArg::Scalar(n), ExtractedArg::Scalar(w)] = &term.children[..] else {
            panic!("expected an indexed literal")
        };
        assert_eq!((*w, t.resolve_int(*n)), (width, Some(expected)));
        assert_ne!(table::find(t, root), table::find(t, unrelated));
    }
}

#[test]
fn shared_dag() {
    let p = plan(
        "use std::{Nat, Pass, extract};
        pub type Tree { value: Nat }
        pub let leaf(i: Nat): Tree;
        pub let add(x: Tree, y: Tree): Tree;
        pub fn run(x: Tree, y: Tree, z: Tree) -> Pass<Tree> {
            extract(x); extract(y); extract(z)
        }",
    );
    let mut db = vm::instantiate(&p, &ExternRegistry::new()).unwrap();
    let t = db.table_mut(TableId(0)).unwrap();
    let leaf = table::insert(t, ctor(&p, "leaf"), &[0], None, &[])
        .unwrap()
        .1;
    let add = ctor(&p, "add");
    let mut x = leaf;
    for _ in 0..14 {
        x = table::insert(t, add, &[x, x], None, &[]).unwrap().1;
    }
    let missing = table::make_node(t);
    let cycle = table::make_node(t);
    table::insert(t, add, &[cycle, leaf], Some(cycle), &[]).unwrap();
    let r = egraph::extract_outcomes(t, &[leaf, x, missing, cycle], 14).unwrap();
    assert!(r[0].is_ok());
    assert_eq!(r[1], Err(Error::ExtractionBudget { limit: 14 }));
    assert_eq!(r[2], Err(Error::Unextractable { id: missing }));
    assert_eq!(r[3], Err(Error::ExtractionCycle { id: cycle }));
    let r = egraph::extract_many_bounded(t, &[x], 15).unwrap();
    assert_eq!(r[0].as_ref().map(|t| t.cost), Some(32767));
    let roots = [x, missing, leaf];
    let direct = vm::execute_on_table(t, &p, &roots).unwrap();
    let scheduled = vm::execute(&mut db, &p, &roots).unwrap();
    for r in [direct, scheduled] {
        assert_eq!(
            r.extractions.iter().map(|e| e.root).collect::<Vec<_>>(),
            roots
        );
        assert_eq!(r.extractions[0].result, Ok(0));
        assert_eq!(
            r.extractions[1].result,
            Err(Error::Unextractable { id: missing })
        );
        assert_eq!(r.extractions[2].result, Ok(1));
        assert_eq!(r.extracted[1].eclass, leaf);
        let mut node = &r.extracted[0];
        assert_eq!(node.cost, 32767);
        for _ in 0..14 {
            let [ExtractedArg::Term(a), ExtractedArg::Term(b)] = &node.children[..] else {
                panic!("expected shared children")
            };
            assert!(std::sync::Arc::ptr_eq(a, b));
            node = a;
        }
        assert_eq!(node.eclass, leaf);
    }
}
