use graphlog_core::Type;
use graphlog_lang::{compile_file, compile_source};
use std::path::Path;

const TIR: &str = include_str!("../../examples/tir.glog");

#[test]
fn indexed_operands() {
    let renamed = TIR
        .replace("Operation", "Instruction")
        .replace("Operand", "Reference")
        .replace("ExprTy", "Payload")
        .replace("operands", "ins")
        .replace("results", "outs")
        .replace("interfaces", "traits")
        .replace("exec", "eval");
    for src in [TIR, &renamed] {
        let probe = |expr: &str| compile_source(&format!("{src}\npub let probe = {expr};"));
        let (program, _) = probe("muli<32>(constant<32>(1),constant<32>(2))")
            .unwrap()
            .compile_program("run")
            .unwrap();
        let ctors = &program.tables[0].ctors;
        let mul = ctors.iter().find(|c| c.name == "builtin.muli").unwrap();
        assert_eq!(mul.key_types, [Type::Node, Type::Node, Type::Nat]);
        assert_eq!(mul.cost, 4);
        assert_eq!(mul.commutative, Some((0, 1)));
        assert!(
            ctors
                .iter()
                .any(|c| c.name == "defined" && c.key_types == [Type::Node, Type::Node])
        );
        probe("muli(constant<32>(1),constant<32>(2))").unwrap();
        let field = if src == TIR { "exec" } else { "eval" };
        assert!(probe(&format!("Rule::Fold(muli<32>, constant<64>, muli_op<32>.{field}, constant_op<64>.{field}, bits::to_int<64>)")).is_err());
        for bad in [
            "muli<32>(true,false)",
            "muli<32>(constant<32>(1),constant<64>(2))",
            "muli(constant<32>(1),constant<64>(2))",
            "constant(1)",
            "constant<true>(1)",
        ] {
            assert!(probe(bad).is_err(), "{bad}");
        }
    }
}

#[test]
fn omitted_indices() {
    let source = "use std::Nat;
        pub type Vertex<g: Nat>;
        pub fn first<g: Nat>(a: Vertex<g>, b: Vertex<g>) -> Vertex<g> { a }
        pub let a: Vertex<1>;
        pub let b: Vertex<2>;";
    for index in ["", "<1>"] {
        for (args, valid) in [("a,a", true), ("a,b", false), ("1,2", false)] {
            let call = format!("first{index}({args})");
            let result = compile_source(&format!("{source} pub let probe: Vertex<1> = {call};"));
            assert_eq!(result.is_ok(), valid, "{call}: {:?}", result.err());
        }
    }
    for (args, valid) in [("a,a", true), ("a,b", false), ("1,2", false)] {
        assert_eq!(
            compile_source(&format!("{source} pub let probe = first({args});")).is_ok(),
            valid
        );
    }
}

#[test]
fn graph_rules() {
    compile_file(Path::new("../../../tir/checks/Inputs/graphlog-rules.glog"))
        .unwrap()
        .compile_program("run")
        .unwrap();
}

#[test]
fn spelling_cannot_grant_a_coercion_or_change_a_column() {
    assert!(compile_source("mod std { pub type Int; }").is_err());
    compile_source("pub type List; pub let items: std::List<std::Int> = [1];").unwrap();
    for name in ["Type", "Operation", "Instruction", "OpNode"] {
        let src = format!(
            "use std::{{Nat, String, Pass, extract}};
            pub type {name} {{ name: String, operands: Nat, results: Nat }}
            pub enum Operand<t: {name}> {{ Get }}
            pub enum ExprTy {{ Ir({name}) }}
            pub enum Rewrite {{ Done }}
            pub let tag = {name} {{ name: \"constant\", operands: 0, results: 0 }};
            pub let Count = Nat;
            pub let edge(t: {name}, v: Operand<t>, n: Count): Prop;
            pub fn run(x: Nat) -> Pass<Nat> {{ extract(x) }}"
        );
        let checked = compile_source(&src).unwrap();
        let p = graphlog_lang::lower::lower_pass(&checked.signature, "run").unwrap();
        let ctors = &p.tables[0].ctors;
        assert_eq!(ctors.len(), 1);
        assert_eq!(ctors[0].name, "edge");
        assert_eq!(ctors[0].key_types, [Type::Node, Type::Node, Type::Nat]);
        for bad in [
            "pub let x = tag(true);",
            "pub let x: tag;",
            "pub let x: ExprTy = tag;",
            "pub let x: Rewrite = |i: Nat| Rewrite::Done;",
        ] {
            assert!(compile_source(&format!("{src} {bad}")).is_err(), "{bad}");
        }
    }
}

#[test]
fn inference_replays_the_complete_signature() {
    let source = "use std::{Int, Nat, Bool, List, map};
      pub type Vertex<g: Nat>;
      pub type Entry { index: Nat, v: Vertex<index> }
      pub let start: Entry;
      pub type Pair<A: Set> { a: A, b: A }
      pub enum Link { Edge<g: Nat>(Vertex<g>, Vertex<g>) }
      pub let x: Vertex<1>;
      pub let y: Vertex<2>;
      pub let fresh<g: Nat>(n: Int): Vertex<g>;
      pub fn id<A: Set>(a: A) -> A { a }
      pub fn apply<A: Set, B: Set>(f: A -> B, a: A) -> B { f(a) }";
    for good in [
        "pub let a: Vertex<1> = fresh(1);",
        "pub let a: Vertex<1> = id(x);",
        "pub let a: Vertex<1> = Pair { a: x, b: x }.a;",
        "pub let a = Link::Edge(x,x);",
        "pub let a: List<Vertex<1>> = map(|z| id(z), [x]);",
        "pub let a: Vertex<1> = apply(|z| z, x);",
    ] {
        compile_source(&format!("{source} {good}")).unwrap_or_else(|e| panic!("{good}: {e}"));
    }
    for bad in [
        "pub let a = Entry { index: 2, ..start };",
        "pub let a = fresh(1);",
        "pub let a = Link::Edge(x,y);",
        "pub let a = Link::Edge(1,2);",
        "pub let a = Pair { a: x, b: y };",
        "pub let a: Vertex<1> = id(y);",
        "pub let a = [true,1];",
        "pub let a = x == y;",
        "pub let a = true + 1;",
        "pub let a: Vertex<true>;",
        "pub let a: Vertex;",
        "pub let a: Vertex<1,2>;",
        "pub let a: 1;",
        "pub let a: Set = Set;",
        "pub let a: Type_1 = Type_1;",
        "pub let a: Set = List<Set>;",
        "pub let a: Set = Set -> Int;",
        "pub let a: Set = (Int, Set);",
        "pub let a = |x| x(x);",
        "pub let a: std::Any = true;",
        "pub let a: Nat = id(1);",
        "pub let a: Set = 1;",
        "pub let a: Set = Pair<Set>;",
        "pub type Box { kind: Set } pub let a: Set = Box;",
        "pub type Box { x: Later } pub let a: Set = Box; pub type Later { kind: Set }",
        "pub enum Pack { P((Set, Pack)) } pub let a: Set = Pack;",
        "pub let a = Pair { a: 1, b: 2, extra: true };",
        "pub let one: Int = 1; pub let a: Nat = one;",
        "pub let a = apply(|z: Bool| z, x);",
    ] {
        assert!(compile_source(&format!("{source} {bad}")).is_err(), "{bad}");
    }
}

#[test]
fn ordinary_let_polymorphism() {
    compile_source("pub let id = |x| x; pub let a = id(1);").unwrap();
    compile_source(
        "use std::{Int, Bool};
        pub let id = |x| x;
        pub let twice = |f,x| f(f(x));
        pub let inc = |x| x + 1;
        pub let c: Int = twice(inc, 1);
        pub let a: Int = id(1);
        pub let b: Bool = id(true);
        pub fn both() -> (Int, Bool) {
            let copy = |x| x;
            (copy(1), copy(false))
        }",
    )
    .unwrap();
}

#[test]
fn schema_requires_a_typed_constructor() {
    let source = "use std::{Int, Bool, Pass, extract};
        use std::graph::constructor;
        pub type Tree { value: Int }
        pub enum Tag { First, Last }
        pub let label(a: Tree, b: Tree): Tag;
        pub let join(a: Tree, b: Tree): Tree;
        pub let leaf(i: Int): Tree;
        pub fn run(x: Tree) -> Pass<Tree> { extract(x) }";
    let declare = |f: &str| {
        compile_source(&format!(
            "{source} pub let schema = constructor({f}, (\"join\", 3, true, false));"
        ))
    };
    let checked = declare("join").unwrap();
    let schema = graphlog_lang::lower::lower_pass(&checked.signature, "run").unwrap();
    let join = schema.tables[0]
        .ctors
        .iter()
        .find(|c| c.name == "join")
        .unwrap();
    assert_eq!(join.cost, 3);
    assert_eq!(join.commutative, Some((0, 1)));
    for f in ["label", "leaf", "join(leaf(1))", "true"] {
        assert!(declare(f).is_err(), "{f}");
    }
}

#[test]
fn graph_and_symbolic_clients() {
    for source in [
        "use std::{Nat, Pass, Option};
         use std::graph::scc;
         pub let edges(x: Nat, y: Nat): Prop;
         pub let component(x: Nat, c: Nat): Prop;
         pub let cyclic(x: Nat): Prop;
         pub fn run() -> Pass<()> { scc(edges, Option::Some(component), Option::Some(cyclic)) }",
        "use std::{Nat, Pass, Rule, saturate};
         use std::sem::{Expr, Sym};
         use std::smt::is_valid;
         use std::{Bits, Bool};
         pub let src(x: Sym<Bits<8>>): Prop;
         pub let dst(x: Expr<Bits<8>>): Prop;
         pub let rule = Rule::Forall(|x: Sym<Bits<8>>| Rule::InferCond(src(x) && is_valid((x + x) == (x + x)),dst(x)));
         pub fn run() -> Pass<()> { saturate([rule]) }"
    ] {
        compile_source(source).unwrap().compile_program("run").unwrap();
    }
}
