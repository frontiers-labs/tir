use std::{
    env, fs,
    path::PathBuf,
    process::{Command, Output},
    sync::atomic::{AtomicU64, Ordering},
};
use tir_cdsl::{
    OutputKind::{Lean, OpDef, Program as RustProgram},
    compile_source,
    format::{FormatOptions, format_source},
};
use tir_egglog::{EGraph, Program, Schedule};

#[derive(Debug)]
struct Sources(PathBuf);

impl Sources {
    fn new() -> Self {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let path = std::env::temp_dir().join(format!(
            "cdsl-executable-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&path).unwrap();
        Self(path)
    }

    fn write(&self, name: &str, source: &str) -> PathBuf {
        let path = self.0.join(name);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(&path, source).unwrap();
        path
    }

    fn run_batch(&self, test: &str, batch: &str) -> Output {
        Command::new(env::current_exe().unwrap())
            .args(["--exact", test, "--nocapture"])
            .env("CARGO_MANIFEST_DIR", &self.0)
            .env("CARGO_PKG_NAME", "fixture")
            .env("OUT_DIR", self.0.join("out"))
            .env("CDSL_TEST_BUILD_BATCH", batch)
            .output()
            .unwrap()
    }
}

impl Drop for Sources {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
fn build_script_compile_filters_modules_and_rejects_duplicate_outputs() {
    if let Ok(batch) = env::var("CDSL_TEST_BUILD_BATCH") {
        tir_cdsl::compile(batch.lines().map(|line| {
            let mut parts = line.split('\t');
            let kind = parts.next().unwrap();
            let filter = parts.next().unwrap();
            let dest = parts.next().unwrap();
            let out = match kind {
                "opdef" => OpDef(dest),
                "program" => RustProgram(dest),
                "lean" => Lean(dest),
                other => panic!("unexpected kind {other}"),
            };
            (filter, out)
        }))
        .unwrap();
        return;
    }

    let sources = Sources::new();
    sources.write(
        "defs/lib.cdsl",
        r#"
use std::core::*;

pub mod first {
    use std::core::*;
    use std::bits;

    pub enum FirstTag { Alpha, Beta }

    pub let addi<w: Nat> = op {
        signature: (lhs: Bits<w>, rhs: Bits<w>) -> (res: Bits<w>),
        attributes: { nsw: Option<Bool> },
        exec: |lhs, rhs| bits::add_wrap(lhs, rhs),
        interfaces: (Pure, Commutative),
    };
}

pub mod second {
    use std::core::*;
    pub let Edge: Relation<(Int, Int)>;
    pub let Reach: Relation<(Int, Int)>;
    let r_base<x, y>: Rule(Edge(x, y) -> Reach(x, y));
    pub let run = || -> Schedule { Schedule::Saturate(List(r_base)) };
}
"#,
    );

    let batch = "opdef\tfixture::first::*\tnested/first.rs\nprogram\tfixture::second::*\tsecond.rs\nlean\tfixture::*\tproofs.lean\n";
    let built = sources.run_batch(
        "build_script_compile_filters_modules_and_rejects_duplicate_outputs",
        batch,
    );
    assert!(
        built.status.success(),
        "{}",
        String::from_utf8_lossy(&built.stderr)
    );

    let first_rs = fs::read_to_string(sources.0.join("out/nested/first.rs")).unwrap();
    assert!(first_rs.contains("pub enum FirstTag"), "{first_rs}");
    assert!(first_rs.contains("pub struct AddiOp"), "{first_rs}");
    assert!(!first_rs.contains("Edge"), "{first_rs}");

    let second_rs = fs::read_to_string(sources.0.join("out/second.rs")).unwrap();
    assert!(second_rs.contains("pub fn table_edge"), "{second_rs}");
    assert!(second_rs.contains("pub fn schedule_run"), "{second_rs}");
    assert!(!second_rs.contains("AddiOp"), "{second_rs}");

    let lean = fs::read_to_string(sources.0.join("out/proofs.lean")).unwrap();
    assert!(lean.contains("first"), "{lean}");

    // Duplicate destination must fail without clobbering existing outputs.
    let sentinel = sources.write("out/nested/first.rs", "sentinel");
    let dup = sources.run_batch(
        "build_script_compile_filters_modules_and_rejects_duplicate_outputs",
        "opdef\tfixture::first::*\tnested/first.rs\nprogram\tfixture::second::*\tnested/../nested/first.rs\n",
    );
    let stderr = String::from_utf8_lossy(&dup.stderr);
    assert!(
        !dup.status.success() && stderr.contains("duplicate Rust output"),
        "{stderr}"
    );
    assert_eq!(fs::read_to_string(&sentinel).unwrap(), "sentinel");
}

#[test]
fn tegg_bytecode_executes_joins_seminaive_negation_merges_and_action_prims() {
    let source = r#"
use std::core::*;

let prog: EgglogProgram = EgglogProgram::ProgramFull(
    List(
        SortDecl::BaseSort("i64"),
        SortDecl::EqSort("Tag"),
    ),
    List(),
    List(
        TableDecl::Relation("Edge", List("i64", "i64")),
        TableDecl::Relation("Blocked", List("i64")),
        TableDecl::Relation("Reach", List("i64", "i64")),
        TableDecl::Constructor("Tag::Mark", List("i64", "Tag")),
        TableDecl::Relation("Marked", List("Tag", "i64")),
        TableDecl::Function("Best", List("i64", "i64"), "min"),
    ),
    List(
        Ruleset::Ruleset(
            "reach",
            List(
                Rule::Clause(
                    "base",
                    List(
                        Fact::Row("Edge", List(Atom::Var("a"), Atom::Var("b"))),
                        Fact::NotRow("Blocked", List(Atom::Var("b"))),
                    ),
                    List(
                        Action::Insert("Reach", List(Atom::Var("a"), Atom::Var("b"))),
                        Action::Insert(
                            "Marked",
                            List(
                                Atom::Call("Tag::Mark", List(Atom::Var("a"))),
                                Atom::Call("+", List(Atom::Var("b"), Atom::IntLit(10))),
                            ),
                        ),
                        Action::Insert("Best", List(Atom::Var("a"), Atom::Var("b"))),
                    ),
                ),
                Rule::Clause(
                    "step",
                    List(
                        Fact::Row("Reach", List(Atom::Var("a"), Atom::Var("b"))),
                        Fact::Row("Edge", List(Atom::Var("b"), Atom::Var("c"))),
                        Fact::NotRow("Blocked", List(Atom::Var("c"))),
                    ),
                    List(
                        Action::Insert("Reach", List(Atom::Var("a"), Atom::Var("c"))),
                        Action::Insert("Best", List(Atom::Var("a"), Atom::Var("c"))),
                    ),
                ),
            ),
            false,
            false,
        ),
    ),
    Schedule::RunNamed("reach", 0),
);
"#;

    let mut checked = compile_source(source).unwrap();
    let bytes = checked.emit_tegg().unwrap();

    let mut engine = EGraph::default();
    let db = engine.database_mut();
    let mut program = Program::from_bytes(&bytes, db).unwrap();
    let edge = db.table("Edge").unwrap();
    let blocked = db.table("Blocked").unwrap();
    db.insert(edge, &[db.base(1_i64), db.base(3_i64)]).unwrap();
    db.insert(edge, &[db.base(1_i64), db.base(2_i64)]).unwrap();
    db.insert(edge, &[db.base(2_i64), db.base(4_i64)]).unwrap();
    db.insert(edge, &[db.base(4_i64), db.base(5_i64)]).unwrap();
    db.insert(blocked, &[db.base(5_i64)]).unwrap();

    program
        .run(db, &Schedule::saturate(Schedule::run("reach")), &[])
        .unwrap();

    let mut reach: Vec<(i64, i64)> = db
        .rows(db.table("Reach").unwrap())
        .map(|row| (db.base_value::<i64>(row[0]), db.base_value::<i64>(row[1])))
        .collect();
    reach.sort_unstable();
    assert_eq!(reach, vec![(1, 2), (1, 3), (1, 4), (2, 4)]);

    // `Best` merges with `min`: from node 1, reachable {2, 3, 4} -> min is 2.
    let best_tbl = db.table("Best").unwrap();
    let best_1 = db.lookup(best_tbl, &[db.base(1_i64)]).unwrap();
    assert_eq!(db.base_value::<i64>(best_1), 2);

    // `Marked` combined constructor `Tag::Mark(a)` and action primitive `b + 10`.
    let mut marked: Vec<i64> = db
        .rows(db.table("Marked").unwrap())
        .map(|row| db.base_value::<i64>(row[1]))
        .collect();
    marked.sort_unstable();
    assert_eq!(marked, vec![12, 13, 14]);
}

#[test]
fn cdslc_cli_emits_typed_egg_tegg_rust_and_lean() {
    let sources = Sources::new();
    let input = sources.write(
        "prog.cdsl",
        r#"
use std::core::*;

pub let prog: EgglogProgram = EgglogProgram::ProgramFull(
    List(SortDecl::BaseSort("i64")),
    List(),
    List(
        TableDecl::Relation("In", List("i64")),
        TableDecl::Relation("Out", List("i64")),
    ),
    List(
        Ruleset::Ruleset(
            "copy",
            List(
                Rule::Clause(
                    "shift",
                    List(Fact::Row("In", List(Atom::Var("x")))),
                    List(Action::Insert("Out", List(Atom::Call("+", List(Atom::Var("x"), Atom::IntLit(7)))))),
                ),
            ),
            false,
            false,
        ),
    ),
    Schedule::RunNamed("copy", 1),
);
"#,
    );

    for (emit, needle) in [
        ("typed", "Typechecked"),
        ("egg", "(rule"),
        ("rust", "pub const"),
        ("lean", "def prog"),
    ] {
        let out = Command::new(env!("CARGO_BIN_EXE_cdslc"))
            .args([
                "--input",
                input.to_str().unwrap(),
                "--emit",
                emit,
                "--output",
                "-",
            ])
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "emit={emit}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        let text = String::from_utf8(out.stdout).unwrap();
        assert!(
            text.contains(needle),
            "emit={emit} missing {needle:?}: {text}"
        );
    }

    let tegg_file = sources.0.join("prog.tegg");
    let out = Command::new(env!("CARGO_BIN_EXE_cdslc"))
        .args([
            "--input",
            input.to_str().unwrap(),
            "--emit",
            "tegg",
            "--output",
            tegg_file.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let bytes = fs::read(&tegg_file).unwrap();
    let mut engine = EGraph::default();
    let db = engine.database_mut();
    let mut program = Program::from_bytes(&bytes, db).unwrap();
    db.insert(db.table("In").unwrap(), &[db.base(5_i64)])
        .unwrap();
    program.run(db, &Schedule::run("copy"), &[]).unwrap();
    let vals: Vec<i64> = db
        .rows(db.table("Out").unwrap())
        .map(|row| db.base_value::<i64>(row[0]))
        .collect();
    assert_eq!(vals, vec![12]);
}

#[test]
fn prop_elimination_restriction_and_erasure() {
    // Eliminating a 2-ctor Prop into Type must be rejected by the kernel.
    let err = compile_source(
        r#"
enum ChoiceP: Prop { Left, Right }
pub let leak = |p: ChoiceP| -> Int {
    match p {
        ChoiceP::Left => 0,
        ChoiceP::Right => 1,
    }
};
"#,
    )
    .unwrap_err();
    assert!(
        err.to_string().contains("cannot eliminate Prop"),
        "unexpected error: {err}"
    );

    // Eliminating Prop into Prop is valid, and Prop witnesses erase from Rust
    // while surviving in Lean 4 output.
    let mut ok = compile_source(
        r#"
enum OrP: Prop { Inl, Inr }
pub let swap_or = |p: OrP| -> OrP {
    match p {
        OrP::Inl => OrP::Inr,
        OrP::Inr => OrP::Inl,
    }
};
pub let keep_val = |x: Int, _p: OrP| -> Int { x + 1 };
"#,
    )
    .unwrap();
    let lean = ok.emit_lean();
    assert!(lean.contains("inductive OrP : Prop"));
    let rust = ok.emit_rust().unwrap();
    assert!(!rust.contains("enum OrP"));
    assert!(rust.contains("pub fn keep_val"));
}

#[test]
fn formatter_is_idempotent_and_preserves_typechecking() {
    let raw = r#"
enum Color{Red,Green,Blue}
pub let to_int=|c:Color|->Int{match c{Color::Red=>1,Color::Green=>2,Color::Blue=>3,}};
"#;
    let first = format_source(raw, FormatOptions::default()).unwrap();
    let second = format_source(&first, FormatOptions::default()).unwrap();
    assert_eq!(first, second);
    compile_source(&second).unwrap();
}

#[test]
fn table_merge_with_lowers_primitives_lambdas_and_externs() {
    use tir_egglog::sort::BigInt;

    let source = r#"
use std::core::*;
use std::bigint::bigint;

let bigint_or: (BigInt, BigInt) -> BigInt;
extract egglog bigint_or => "bit_or";

let host_merge: (Int, Int) -> Int;

pub let KnownZeros: Table<Int, BigInt, Merge::With(bigint_or)>;
pub let Sum: Table<Int, Int, Merge::With(|a, b| a + b)>;
pub let Custom: Table<Int, Int, Merge::With(host_merge)>;

let seed_bits: Rule(() -> (KnownZeros(1, bigint(5)), KnownZeros(1, bigint(3))));
let seed_sum: Rule(() -> (Sum(1, 10), Sum(1, 32)));
let seed_custom: Rule(() -> (Custom(1, 4), Custom(1, 9)));

pub let run: Schedule = Schedule::Once(List(seed_bits, seed_sum, seed_custom));
"#;

    let mut checked = compile_source(source).unwrap();
    let ml = checked
        .erase_for_mode(None, tir_cdsl::erase::EraseMode::Program)
        .unwrap();
    let bundle = ml
        .decls
        .iter()
        .find_map(|d| match d {
            tir_cdsl::erase::MlDecl::ProgramBundle(b) => Some(b),
            _ => None,
        })
        .expect("program bundle");
    // Built-in egglog primitive must not generate a host binder; private custom extern must be kept.
    assert!(
        bundle.externs.iter().all(|e| e.engine_name != "bigint_or"),
        "unexpected host extern for built-in egglog primitive: {:?}",
        bundle.externs
    );
    assert!(
        bundle.externs.iter().any(|e| e.engine_name == "host_merge"),
        "missing private Merge::With extern in bundle: {:?}",
        bundle.externs
    );

    let mut engine = EGraph::default();
    let db = engine.database_mut();
    let i64_sort = db.sort("i64").unwrap();
    db.add_primitive(
        "host_merge",
        tir_egglog::Signature {
            inputs: vec![i64_sort, i64_sort],
            output: i64_sort,
        },
        |ctx, args| {
            let a = ctx.base_value::<i64>(args[0]);
            let b = ctx.base_value::<i64>(args[1]);
            Some(ctx.base(a * 100 + b))
        },
    );

    let _ = Program::from_bytes(&bundle.catalog_bytes, db).unwrap();
    let mut program = Program::from_bytes(bundle.code_bytes.as_deref().unwrap(), db).unwrap();
    let sched = match &bundle.schedules[0].schedule {
        tir_cdsl::tegg::IrSchedule::Run(rs, 1) => Schedule::run(rs),
        other => panic!("unexpected schedule: {other:?}"),
    };
    program.run(db, &sched, &[]).unwrap();

    let zeros = db
        .lookup(db.table("KnownZeros").unwrap(), &[db.base(1_i64)])
        .unwrap();
    assert_eq!(db.base_value::<BigInt>(zeros), BigInt::new(7));

    let sum = db
        .lookup(db.table("Sum").unwrap(), &[db.base(1_i64)])
        .unwrap();
    assert_eq!(db.base_value::<i64>(sum), 42);

    let custom = db
        .lookup(db.table("Custom").unwrap(), &[db.base(1_i64)])
        .unwrap();
    assert_eq!(db.base_value::<i64>(custom), 409);

    // Unsupported multi-op Merge::With body must fail cleanly instead of emitting `"custom"`.
    let mut bad = compile_source(
        r#"
use std::core::*;
pub let Bad: Table<Int, Int, Merge::With(|a, b| (a + b) + 1)>;
let seed: Rule(() -> Bad(1, 2));
pub let run: Schedule = Schedule::Once(List(seed));
"#,
    )
    .unwrap();
    let err = bad
        .erase_for_mode(None, tir_cdsl::erase::EraseMode::Program)
        .unwrap_err();
    assert!(
        err.to_string().contains("Merge::With"),
        "unexpected error: {err}"
    );
}

#[test]
fn container_sorts_mutually_recursive_enums_and_rewrite_lowering_execute() {
    use tir_egglog::{
        Database, ExtractRoot,
        extract::DEFAULT_COST_MODEL,
        sort::{Container, VecKind},
    };

    let source = r#"
use std::core::*;
use std::bits;

pub mod ops {
    use std::core::*;
    use std::bits;

    pub let addi<w: Nat> = op {
        signature: (lhs: Bits<w>, rhs: Bits<w>) -> (res: Bits<w>),
        exec: |lhs, rhs| bits::add_wrap(lhs, rhs),
        interfaces: (Pure, Commutative),
    };

    pub let muli<w: Nat> = op {
        signature: (lhs: Bits<w>, rhs: Bits<w>) -> (res: Bits<w>),
        exec: |lhs, rhs| bits::mul_wrap(lhs, rhs),
        interfaces: (Pure, Commutative),
    };
}

pub enum Op {
    Node(OperationKind, Vec<Val>),
}

pub enum Val {
    Res(Op, Int),
    Leaf(Int),
}

extract egglog Op => "Op" [ Node => "OpNode" ];
extract egglog Val => "Val" [ Res => "Res", Leaf => "Leaf" ];

pub let Root: Relation<(Val,)>;

let match_args = rec |mt: (Term, Int) -> (Atom, List<Fact>, Int), args_v: Atom, idx: Int, ts: List<Term>, next: Int| -> (List<Fact>, Int) {
    match ts {
        List::Nil => (List(fact(vec_length(args_v) == int_lit(idx))), next),
        List::Cons(t, rest) => {
            let cur = mt(t, next);
            let tail = match_args(mt, args_v, idx + 1, rest, cur._2);
            (
                append(
                    List(fact(vec_get(args_v, int_lit(idx)) == cur._0)),
                    append(cur._1, tail._0),
                ),
                tail._1,
            )
        },
    }
};

let match_term = rec |t: Term, next: Int| -> (Atom, List<Fact>, Int) {
    match t {
        Term::TVar(a) => (a, List(), next),
        Term::TOp(op_def, operands) => {
            let op_v = Atom::VarId(next);
            let args_v = Atom::VarId(next + 1);
            let res_v = Atom::VarId(next + 2);
            let sub = match_args(match_term, args_v, 0, operands, next + 3);
            (
                res_v,
                append(
                    List(
                        fact(Op::Node(op_decl_atom(op_def), args_v) == op_v),
                        fact(Val::Res(op_v, 0) == res_v),
                    ),
                    sub._0,
                ),
                sub._1,
            )
        },
        _ => (Atom::VarId(next), List(), next + 1),
    }
};

let build_term = rec |t: Term| -> Atom {
    match t {
        Term::TVar(a) => a,
        Term::TOp(op_def, operands) => {
            let built = map(|o: Term| -> Atom { build_term(o) }, operands);
            atom(Val::Res(Op::Node(op_decl_atom(op_def), vec_of(built)), 0))
        },
        _ => Atom::VarId(0),
    }
};

let lower_one = rec |prefix: String, idx: Int, rw: Rewrite, next: Int| -> Rule {
    match rw {
        Rewrite::Forall(f) =>
            lower_one(prefix, idx, f(Term::TVar(Atom::VarId(next))), next + 1),
        Rewrite::Equiv(lhs, _, rhs) => {
            let m = match_term(lhs, next);
            let target = build_term(rhs);
            Rule::ClauseIdx(prefix, idx, m._1, List(action(union(m._0, target))))
        },
        Rewrite::Refine(lhs, _, rhs) => {
            let m = match_term(lhs, next);
            let target = build_term(rhs);
            Rule::ClauseIdx(prefix, idx, m._1, List(action(union(m._0, target))))
        },
        Rewrite::Raw(r) => r,
    }
};

pub let lower_rewrites = |prefix: String, rules: List<Rewrite>| -> List<Rule> {
    map_indexed(0, |i: Int, rw: Rewrite| -> Rule { lower_one(prefix, i, rw, 0) }, rules)
};

extract egglog lower_rewrites => "@rewrite_lower";
extract rust match_args     => "@ct";
extract rust match_term     => "@ct";
extract rust build_term     => "@ct";
extract rust lower_one      => "@ct";
extract rust lower_rewrites => "@ct";

let factor_mul<x, y, f>: Rewrite(
    ops::addi(ops::muli(x, f), ops::muli(y, f)) -> ops::muli(ops::addi(x, y), f)
);
extract rust factor_mul => "@ct";

pub let rewrites = || -> List<Rewrite> { List(factor_mul) };
"#;

    let mut checked = compile_source(source).unwrap();
    let ml = checked
        .erase_for_mode(None, tir_cdsl::erase::EraseMode::Program)
        .unwrap();
    let bundle = ml
        .decls
        .iter()
        .find_map(|d| match d {
            tir_cdsl::erase::MlDecl::ProgramBundle(b) => Some(b),
            _ => None,
        })
        .expect("program bundle");

    let mut engine = EGraph::default();
    let db = engine.database_mut();
    struct AddiDecl;
    impl tir_egglog::NativeDeclaration for AddiDecl {
        const NAME: &'static str = "ops.addi";
        const SYMBOL: &'static str = "@cdsl:decl:ops.addi";
    }
    struct MuliDecl;
    impl tir_egglog::NativeDeclaration for MuliDecl {
        const NAME: &'static str = "ops.muli";
        const SYMBOL: &'static str = "@cdsl:decl:ops.muli";
    }
    db.bind_declaration::<AddiDecl>().unwrap();
    db.bind_declaration::<MuliDecl>().unwrap();

    let _ = Program::from_bytes(&bundle.catalog_bytes, db).unwrap();
    let mut prog = Program::from_bytes(bundle.code_bytes.as_deref().unwrap(), db).unwrap();

    let op_node = db.table("OpNode").unwrap();
    let res_tbl = db.table("Res").unwrap();
    let leaf_tbl = db.table("Leaf").unwrap();
    let root_tbl = db.table("Root").unwrap();

    let addi = db.base(db.declaration("@cdsl:decl:ops.addi").unwrap());
    let muli = db.base(db.declaration("@cdsl:decl:ops.muli").unwrap());
    let zero = db.base(0_i64);
    let x = db.entry(leaf_tbl, &[db.base(1_i64)]).unwrap();
    let y = db.entry(leaf_tbl, &[db.base(2_i64)]).unwrap();
    let f = db.entry(leaf_tbl, &[db.base(3_i64)]).unwrap();

    let mk_bin = |db: &mut Database, op_k, a, b| {
        let vec = db.container(Container::<VecKind>::new(vec![a, b], [true, true]));
        let op = db.entry(op_node, &[op_k, vec]).unwrap();
        db.entry(res_tbl, &[op, zero]).unwrap()
    };

    let xf = mk_bin(db, muli, x, f);
    let yf = mk_bin(db, muli, y, f);
    let sum = mk_bin(db, addi, xf, yf);
    db.insert(root_tbl, &[sum]).unwrap();
    db.rebuild().unwrap();

    let mark = db.mark();
    let color = db.color(&[]);
    let rs_name = bundle.collections[0].ruleset_name.as_str();
    Program::saturate_in(db, color, &mut [(&mut prog, rs_name)], &[]).unwrap();
    db.commit_extracted_in(
        color,
        mark,
        &[ExtractRoot::Table(root_tbl)],
        &[],
        DEFAULT_COST_MODEL,
    )
    .unwrap();

    // After factoring `addi(muli(x, f), muli(y, f)) -> muli(addi(x, y), f)`,
    // the single root must be `Res(OpNode(muli, [Res(OpNode(addi, [x, y]), 0), f]), 0)`.
    let roots: Vec<_> = db.rows(root_tbl).map(|r| r[0]).collect();
    assert_eq!(roots.len(), 1);
    let root_op = db
        .rows(res_tbl)
        .find(|r| db.find(r[2]) == db.find(roots[0]))
        .expect("root Res row")[0];
    let root_kind = db
        .rows(op_node)
        .find(|r| db.find(r[2]) == db.find(root_op))
        .expect("root OpNode row")[0];
    assert_eq!(db.native_identity(root_kind).unwrap().as_str(), "ops.muli");
    // Unreachable original ops (the two muli + outer addi) must have been swept.
    assert_eq!(db.rows(op_node).count(), 2);
}

#[test]
fn cross_package_eqsat_driver_and_pub_use_compile_without_schema_duplication() {
    if let Ok(batch) = env::var("CDSL_TEST_BUILD_BATCH") {
        let core_lib = PathBuf::from(env::var("CDSL_TEST_CORE_PKG").unwrap());
        let packages = vec![("core_pkg".to_owned(), core_lib)];
        tir_cdsl::compile_with_packages(
            &packages,
            batch.lines().map(|line| {
                let mut parts = line.split('\t');
                let filter = parts.next().unwrap();
                let dest = parts.next().unwrap();
                (filter, RustProgram(dest))
            }),
        )
        .unwrap();
        return;
    }

    let core_sources = Sources::new();
    let core_lib = core_sources.write(
        "defs/lib.cdsl",
        r#"
pub mod ir;
pub mod eqsat;
"#,
    );
    core_sources.write(
        "defs/ir.cdsl",
        r#"
use std::core::*;

pub enum Op {
    Node(OperationKind, Vec<Val>),
}

pub enum Val {
    Res(Op, Int),
}

pub let Root: Relation<Val>;

extract egglog Op => "Op" [ Node => "OpNode" ];
extract egglog Val => "Val" [ Res => "Res" ];

let lower_one = rec |prefix: String, idx: Int, rw: Rewrite, next: Int| -> Rule {
    match rw {
        Rewrite::Forall(f) =>
            lower_one(prefix, idx, f(Term::TVar(Atom::VarId(next))), next + 1),
        Rewrite::Equiv(lhs, _, rhs) => match lhs {
            Term::TOp(op_def, ops) => match ops {
                List::Cons(t0, tail0) => match tail0 {
                    List::Cons(t1, _) => {
                        let a = term_to_atom(t0);
                        let b = term_to_atom(t1);
                        let rv = term_to_atom(rhs);
                        let op_v = Atom::VarId(next);
                        let args_v = Atom::VarId(next + 1);
                        let res_v = Atom::VarId(next + 2);
                        Rule::ClauseIdx(
                            prefix,
                            idx,
                            List(
                                fact(Op::Node(op_decl_atom(op_def), args_v) == op_v),
                                fact(vec_length(args_v) == int_lit(2)),
                                fact(vec_get(args_v, int_lit(0)) == a),
                                fact(vec_get(args_v, int_lit(1)) == b),
                                fact(Val::Res(op_v, 0) == res_v),
                            ),
                            List(action(union(res_v, rv))),
                        )
                    },
                    _ => Rule::ClauseIdx(prefix, idx, List(), List()),
                },
                _ => Rule::ClauseIdx(prefix, idx, List(), List()),
            },
            _ => Rule::ClauseIdx(prefix, idx, List(), List()),
        },
        _ => Rule::ClauseIdx(prefix, idx, List(), List()),
    }
};

pub let lower_rewrites = |prefix: String, rules: List<Rewrite>| -> List<Rule> {
    map_indexed(0, |i: Int, rw: Rewrite| -> Rule { lower_one(prefix, i, rw, 0) }, rules)
};

extract egglog lower_rewrites => "@rewrite_lower";
extract rust lower_one      => "@ct";
extract rust lower_rewrites => "@ct";
"#,
    );
    core_sources.write(
        "defs/eqsat/mod.cdsl",
        r#"
use std::core::*;

mod rewrites;

pub use rewrites::core_rewrites;

pub let run = executable(List(
    saturate(ir::lower_rewrites("core_eqsat", core_rewrites())),
    extract(List(relation_rows(ir::Root)), List(), default_cost)
));
"#,
    );
    core_sources.write(
        "defs/eqsat/rewrites.cdsl",
        r#"
use std::core::*;
use std::bits;

pub let same_op<w: Nat> = op {
    signature: (a: Bits<w>, b: Bits<w>) -> (res: Bits<w>),
    exec: |a, b| bits::and(a, b),
    interfaces: (Pure),
};

let idemp<x>: Rewrite(same_op(x, x) -> x);
extract rust idemp => "@ct";

pub let core_rewrites = || -> List<Rewrite> { List(idemp) };
"#,
    );

    // Compile an executable that uses declarations from another module in the package.
    let core_built = Command::new(env::current_exe().unwrap())
        .args([
            "--exact",
            "cross_package_eqsat_driver_and_pub_use_compile_without_schema_duplication",
            "--nocapture",
        ])
        .env("CARGO_MANIFEST_DIR", &core_sources.0)
        .env("CARGO_PKG_NAME", "core_pkg")
        .env("OUT_DIR", core_sources.0.join("out"))
        .env("CDSL_TEST_CORE_PKG", &core_lib)
        .env("CDSL_TEST_BUILD_BATCH", "core_pkg::eqsat::*\teqsat.rs\n")
        .output()
        .unwrap();
    assert!(
        core_built.status.success(),
        "{}",
        String::from_utf8_lossy(&core_built.stderr)
    );
    let eqsat_rs = fs::read_to_string(core_sources.0.join("out/eqsat.rs")).unwrap();
    assert!(
        eqsat_rs.contains("pub fn core_rewrites() -> ::tir_egglog::RuleCollection"),
        "{eqsat_rs}"
    );
    assert!(
        eqsat_rs.contains("pub fn run() -> ::tir_egglog::Executable"),
        "{eqsat_rs}"
    );
    assert!(!eqsat_rs.contains("pub struct OperationId"), "{eqsat_rs}");

    // Compile an external dialect crate that imports `core_pkg::ir::*` with ZERO duplicated tables.
    let ext_sources = Sources::new();
    ext_sources.write(
        "defs/lib.cdsl",
        r#"
use std::core::*;
use core_pkg::ir::*;
use std::bits;

pub let keep_left<w: Nat> = op {
    signature: (a: Bits<w>, b: Bits<w>) -> (res: Bits<w>),
    exec: |a, b| a,
    interfaces: (Pure),
};

let keep_same<x>: Rewrite(keep_left(x, x) -> x);
extract rust keep_same => "@ct";

pub let ext_rewrites = || -> List<Rewrite> { List(keep_same) };
"#,
    );
    let ext_built = Command::new(env::current_exe().unwrap())
        .args([
            "--exact",
            "cross_package_eqsat_driver_and_pub_use_compile_without_schema_duplication",
            "--nocapture",
        ])
        .env("CARGO_MANIFEST_DIR", &ext_sources.0)
        .env("CARGO_PKG_NAME", "ext_pkg")
        .env("OUT_DIR", ext_sources.0.join("out"))
        .env("CDSL_TEST_CORE_PKG", &core_lib)
        .env("CDSL_TEST_BUILD_BATCH", "ext_pkg::*\text_rules.rs\n")
        .output()
        .unwrap();
    assert!(
        ext_built.status.success(),
        "{}",
        String::from_utf8_lossy(&ext_built.stderr)
    );
    let ext_rs = fs::read_to_string(ext_sources.0.join("out/ext_rules.rs")).unwrap();
    assert!(
        ext_rs.contains("pub fn ext_rewrites() -> ::tir_egglog::RuleCollection"),
        "{ext_rs}"
    );
    assert!(ext_rs.contains("@cdsl:decl:.keep_left"), "{ext_rs}");
}

#[test]
fn container_ordering_and_dag_postorder_run_on_eq_sorts() {
    let mut checked = compile_source(
        r#"
use std::core::*;

pub enum Op { Leaf, Left, Right, Root }

let merge_sets: (Set<Op>, Set<Op>) -> Set<Op>;
extract egglog merge_sets => "set-union";
let merge_maps: (Map<Op, Vec<Op>>, Map<Op, Vec<Op>>) -> Map<Op, Vec<Op>>;
extract egglog merge_maps => "map-union";

pub let Group: Table<Int, Set<Op>, Merge::With(merge_sets)>;
pub let Deps: Table<Int, Map<Op, Vec<Op>>, Merge::With(merge_maps)>;
pub let Order: Table<Int, Vec<Op>, Merge::Unique>;
pub let Slot: Table<Op, Int, Merge::Unique>;

let seed_group: Rule(() -> (
    Group(0, set_of(List(Op::Right))),
    Group(0, set_of(List(Op::Leaf, Op::Left)))
));
let seed_deps: Rule(() -> (
    Deps(0, map_of(List(Op::Root, vec2(Op::Left, Op::Right)))),
    Deps(0, map_of(List(Op::Left, vec1(Op::Leaf)))),
    Deps(0, map_of(List(Op::Right, vec1(Op::Leaf))))
));
let compute<g, m>: Rule((Group(0, g), Deps(0, m)) -> (
    Order(0, dag_postorder(vec1(Op::Root), m)),
    Order(1, vec_filter_not(dag_postorder(vec1(Op::Root), m), set_of(List(Op::Leaf)))),
    Slot(Op::Leaf, set_index(g, Op::Leaf)),
    Slot(Op::Left, set_index(g, Op::Left)),
    Slot(Op::Right, set_index(g, Op::Right))
));

pub let run: Schedule = Schedule::Seq(List(
    Schedule::Once(List(seed_group, seed_deps)),
    Schedule::Once(List(compute))
));
"#,
    )
    .unwrap();
    let ml = checked
        .erase_for_mode(None, tir_cdsl::erase::EraseMode::Program)
        .unwrap();
    let bundle = ml
        .decls
        .iter()
        .find_map(|d| match d {
            tir_cdsl::erase::MlDecl::ProgramBundle(b) => Some(b),
            _ => None,
        })
        .unwrap();

    let mut engine = EGraph::default();
    let db = engine.database_mut();
    let _ = Program::from_bytes(&bundle.catalog_bytes, db).unwrap();
    let mut program = Program::from_bytes(bundle.code_bytes.as_deref().unwrap(), db).unwrap();
    let sched = match &bundle.schedules[0].schedule {
        tir_cdsl::tegg::IrSchedule::Seq(steps) => Schedule::seq(steps.iter().map(|s| match s {
            tir_cdsl::tegg::IrSchedule::Run(rs, 1) => Schedule::run(rs),
            other => panic!("unexpected step: {other:?}"),
        })),
        other => panic!("unexpected schedule: {other:?}"),
    };
    program.run(db, &sched, &[]).unwrap();

    let order_tbl = db.table("Order").unwrap();
    let full = db.lookup(order_tbl, &[db.base(0_i64)]).unwrap();
    let filtered = db.lookup(order_tbl, &[db.base(1_i64)]).unwrap();
    let leaf = db.entry(db.table("Op::Leaf").unwrap(), &[]).unwrap();
    let left = db.entry(db.table("Op::Left").unwrap(), &[]).unwrap();
    let right = db.entry(db.table("Op::Right").unwrap(), &[]).unwrap();
    let root = db.entry(db.table("Op::Root").unwrap(), &[]).unwrap();

    let full_vec = db
        .container_value::<tir_egglog::sort::VecContainer>(full)
        .unwrap();
    assert_eq!(full_vec.data, vec![leaf, left, right, root]);

    let filtered_vec = db
        .container_value::<tir_egglog::sort::VecContainer>(filtered)
        .unwrap();
    assert_eq!(filtered_vec.data, vec![left, right, root]);

    let slot_tbl = db.table("Slot").unwrap();
    let mut slots: Vec<i64> = [leaf, left, right]
        .into_iter()
        .map(|op| db.base_value::<i64>(db.lookup(slot_tbl, &[op]).unwrap()))
        .collect();
    slots.sort_unstable();
    assert_eq!(slots, vec![0, 1, 2]);
}

#[test]
fn opaque_eq_sort_and_fresh_constructor_allocate_and_extract_as_leaves() {
    let mut checked = compile_source(
        r#"
use std::core::*;

pub type BlockId;
extract egglog BlockId => "BlockId";
extract rust BlockId => "BlockId";

pub enum Ref {
    At(BlockId),
}

let merge_sets: (Set<BlockId>, Set<BlockId>) -> Set<BlockId>;
extract egglog merge_sets => "set-union";

let FreshBlock: Fresh<(Int, String), BlockId>;
pub let Block: Table<(Int, String), BlockId, Merge::Unique>;
pub let AllBlocks: Table<Int, Set<BlockId>, Merge::With(merge_sets)>;
pub let RootRef: Table<Int, Ref, Merge::Unique>;

let make_blocks: Rule(() -> (
    Block(0, "entry", FreshBlock(0, "entry")),
    Block(1, "exit", FreshBlock(1, "exit")),
    Block(2, "entry_dup", FreshBlock(0, "entry")),
    AllBlocks(0, set_of(List(FreshBlock(0, "entry"), FreshBlock(1, "exit")))),
    RootRef(0, Ref::At(FreshBlock(0, "entry")))
));

pub let run: Schedule = Schedule::Once(List(make_blocks));
"#,
    )
    .unwrap();
    let ml = checked
        .erase_for_mode(None, tir_cdsl::erase::EraseMode::Program)
        .unwrap();
    let bundle = ml
        .decls
        .iter()
        .find_map(|d| match d {
            tir_cdsl::erase::MlDecl::ProgramBundle(b) => Some(b),
            _ => None,
        })
        .unwrap();

    let mut engine = EGraph::default();
    let db = engine.database_mut();
    let _ = Program::from_bytes(&bundle.catalog_bytes, db).unwrap();
    let mut program = Program::from_bytes(bundle.code_bytes.as_deref().unwrap(), db).unwrap();
    let sched = match &bundle.schedules[0].schedule {
        tir_cdsl::tegg::IrSchedule::Run(rs, 1) => Schedule::run(rs),
        other => panic!("unexpected schedule: {other:?}"),
    };
    program.run(db, &sched, &[]).unwrap();

    let fresh_tbl = db.table("FreshBlock").unwrap();
    assert!(db.schema().table(fresh_tbl).is_unextractable());

    let block_tbl = db.table("Block").unwrap();
    let entry = db
        .lookup(block_tbl, &[db.base(0_i64), db.base("entry".to_owned())])
        .unwrap();
    let exit = db
        .lookup(block_tbl, &[db.base(1_i64), db.base("exit".to_owned())])
        .unwrap();
    let entry_dup = db
        .lookup(
            block_tbl,
            &[db.base(2_i64), db.base("entry_dup".to_owned())],
        )
        .unwrap();
    assert_eq!(db.find(entry), db.find(entry_dup));
    assert_ne!(db.find(entry), db.find(exit));

    let all_tbl = db.table("AllBlocks").unwrap();
    let all_val = db.lookup(all_tbl, &[db.base(0_i64)]).unwrap();
    let all_set = db
        .container_value::<tir_egglog::sort::SetContainer>(all_val)
        .unwrap();
    assert_eq!(all_set.data.len(), 2);

    // BlockId only has an `:unextractable` constructor (`FreshBlock`), so
    // TreeExtractor and commit_extracted_in must treat it as a leaf EqSort.
    let root_tbl = db.table("RootRef").unwrap();
    let root_ref = db.lookup(root_tbl, &[db.base(0_i64)]).unwrap();
    let extractor = tir_egglog::Extractor::new(db);
    let (dag, term) = extractor.best(root_ref).unwrap();
    let tir_egglog::Term::App(head, args) = dag.get(term) else {
        panic!("expected Ref::At term");
    };
    assert_eq!(head, "Ref::At");
    assert_eq!(args.len(), 1);
    assert_eq!(
        dag.get(args[0]),
        &tir_egglog::Term::Var(format!("BlockId#{}", db.find(entry).raw()))
    );
    drop(extractor);

    let mark = db.mark();
    let color = db.color(&[]);
    db.commit_extracted_in(
        color,
        mark,
        &[tir_egglog::ExtractRoot::Table(root_tbl)],
        &[],
        tir_egglog::extract::DEFAULT_COST_MODEL,
    )
    .unwrap();
    let after = db.lookup(root_tbl, &[db.base(0_i64)]).unwrap();
    let at_tbl = db.table("Ref::At").unwrap();
    let expected = db.lookup(at_tbl, &[db.find(entry)]).unwrap();
    assert_eq!(db.find(after), db.find(expected));
}

#[test]
fn ranked_grouping_and_prefix_sum_primitives_work_end_to_end() {
    let mut checked = compile_source(
        r#"
use std::core::*;

pub type Node;
extract egglog Node => "Node";

let FreshNode: Fresh<Int, Node>;

pub let Grouped: Table<Int, Map<Int, Set<Node>>, Merge::With(map_merge_sets)>;
pub let Weights: Table<Int, Map<Int, Int>, Merge::With(map_merge)>;
pub let RankIdx: Relation<(Int, Int)>;
pub let RankTotal: Relation<Int>;
pub let RankGetOk: Relation<Int>;
pub let PrefixOut: Relation<(Int, Int)>;
pub let SumOut: Relation<Int>;

let seed: Rule(() -> (
    Grouped(0, map1(10, set1(FreshNode(1)))),
    Grouped(0, map1(-2, set1(FreshNode(2)))),
    Grouped(0, map1(0, set1(FreshNode(3)))),
    Grouped(0, map1(0, set1(FreshNode(4)))),
    Weights(0, map1(5, 100)),
    Weights(0, map1(1, 3)),
    Weights(0, map1(3, 7))
));

let query<g, w>: Rule((Grouped(0, g), Weights(0, w)) -> (
    RankIdx(2, map_sets_index(g, -2, FreshNode(2))),
    RankIdx(1, map_sets_index(g, 10, FreshNode(1))),
    RankTotal(map_sets_total(g)),
    RankGetOk(map_sets_index(g, -2, map_sets_get(g, 0))),
    PrefixOut(0, map_prefix_sum(w, 0)),
    PrefixOut(3, map_prefix_sum(w, 3)),
    PrefixOut(5, map_prefix_sum(w, 5)),
    PrefixOut(9, map_prefix_sum(w, 9)),
    SumOut(map_sum(w))
));

pub let run: Schedule = Schedule::Seq(List(
    Schedule::Once(List(seed)),
    Schedule::Once(List(query))
));
"#,
    )
    .unwrap();
    let ml = checked
        .erase_for_mode(None, tir_cdsl::erase::EraseMode::Program)
        .unwrap();
    let bundle = ml
        .decls
        .iter()
        .find_map(|d| match d {
            tir_cdsl::erase::MlDecl::ProgramBundle(b) => Some(b),
            _ => None,
        })
        .unwrap();

    let mut engine = EGraph::default();
    let db = engine.database_mut();
    let _ = Program::from_bytes(&bundle.catalog_bytes, db).unwrap();
    let mut program = Program::from_bytes(bundle.code_bytes.as_deref().unwrap(), db).unwrap();
    let sched = match &bundle.schedules[0].schedule {
        tir_cdsl::tegg::IrSchedule::Seq(steps) => Schedule::seq(steps.iter().map(|s| match s {
            tir_cdsl::tegg::IrSchedule::Run(rs, 1) => Schedule::run(rs),
            other => panic!("unexpected step: {other:?}"),
        })),
        other => panic!("unexpected schedule: {other:?}"),
    };
    program.run(db, &sched, &[]).unwrap();

    let mut ranks: Vec<(i64, i64)> = db
        .rows(db.table("RankIdx").unwrap())
        .map(|r| (db.base_value::<i64>(r[0]), db.base_value::<i64>(r[1])))
        .collect();
    ranks.sort();
    assert_eq!(ranks, vec![(1, 3), (2, 0)]);

    let totals: Vec<i64> = db
        .rows(db.table("RankTotal").unwrap())
        .map(|r| db.base_value::<i64>(r[0]))
        .collect();
    assert_eq!(totals, vec![4]);

    let get_ok: Vec<i64> = db
        .rows(db.table("RankGetOk").unwrap())
        .map(|r| db.base_value::<i64>(r[0]))
        .collect();
    assert_eq!(get_ok, vec![0]);

    let mut prefixes: Vec<(i64, i64)> = db
        .rows(db.table("PrefixOut").unwrap())
        .map(|r| (db.base_value::<i64>(r[0]), db.base_value::<i64>(r[1])))
        .collect();
    prefixes.sort();
    assert_eq!(prefixes, vec![(0, 0), (3, 3), (5, 10), (9, 110)]);

    let sums: Vec<i64> = db
        .rows(db.table("SumOut").unwrap())
        .map(|r| db.base_value::<i64>(r[0]))
        .collect();
    assert_eq!(sums, vec![110]);
}

#[test]
fn refined_extraction_is_directed_transitive_cycle_safe_and_cost_driven() {
    let mut checked = compile_source(
        r#"
use std::core::*;

pub enum Expr {
    Leaf(Int),
    Op(String, Expr, Expr),
}
extract egglog Expr => "Expr";

pub let Root: Table<Int, Expr, Merge::Unique>;
pub let OpCost: Table<String, Int, Merge::Min>;
pub let Refines: Relation<(Expr, Expr)>;
pub let ReverseFired: Relation<Int>;

let seed_costs: Rule(() -> (
    OpCost("isa.fast", 10),
    OpCost("isa.slow", 40)
));

let select_add<a, b, e>: Rule(Expr::Op("ir.add", a, b) == e -> (
    Refines(e, Expr::Op("isa.slow", a, b)),
    Refines(Expr::Op("isa.slow", a, b), Expr::Op("isa.fast", a, b)),
    Refines(Expr::Op("isa.fast", a, b), Expr::Op("isa.slow", a, b))
));

// Must NEVER fire because Refines is directed (no union with ir.add).
let reverse_check<a, b, e>: Rule((
    Expr::Op("isa.fast", a, b) == e,
    Expr::Op("ir.add", a, b) == e
) -> ReverseFired(1));

pub let run = || executable(List(
    saturate(List(seed_costs, select_add, reverse_check)),
    extract_refined(
        List(table_keys(Root)),
        List(),
        Refines,
        keyed_cost("Expr::Op", 0, OpCost, 1000000000)
    )
));
"#,
    )
    .unwrap();
    let ml = checked
        .erase_for_mode(None, tir_cdsl::erase::EraseMode::Program)
        .unwrap();
    let bundle = ml
        .decls
        .iter()
        .find_map(|d| match d {
            tir_cdsl::erase::MlDecl::ProgramBundle(b) => Some(b),
            _ => None,
        })
        .unwrap();

    let mut engine = EGraph::default();
    let db = engine.database_mut();
    let _ = Program::from_bytes(&bundle.catalog_bytes, db).unwrap();
    let leaf_tbl = db.table("Expr::Leaf").unwrap();
    let op_tbl = db.table("Expr::Op").unwrap();
    let root_tbl = db.table("Root").unwrap();

    let x = db.entry(leaf_tbl, &[db.base(1_i64)]).unwrap();
    let y = db.entry(leaf_tbl, &[db.base(2_i64)]).unwrap();
    let ir_add = db
        .entry(op_tbl, &[db.base("ir.add".to_owned()), x, y])
        .unwrap();
    let key0 = db.base(0_i64);
    db.insert(root_tbl, &[key0, ir_add]).unwrap();

    let ruleset = match &bundle.executables[0].steps[0] {
        tir_cdsl::erase::MlStep::Saturate(name) => Box::leak(name.clone().into_boxed_str()),
        other => panic!("unexpected first step: {other:?}"),
    };
    assert!(matches!(
        &bundle.executables[0].steps[1],
        tir_cdsl::erase::MlStep::Extract {
            refines: Some(r),
            cost: tir_cdsl::erase::MlCostModel::KeyedTable {
                ctor_table,
                key_col: 0,
                cost_table,
                missing_cost: 1_000_000_000,
            },
            ..
        } if r == "Refines" && ctor_table == "Expr::Op" && cost_table == "OpCost"
    ));

    let code = Box::leak(bundle.code_bytes.clone().unwrap().into_boxed_slice());
    let exec = tir_egglog::Executable::from_static_local(code, None)
        .saturate(ruleset)
        .extract_with(
            &[tir_egglog::RootSpec::TableKeys("Root")],
            &[],
            Some("Refines"),
            tir_egglog::CostSpec::KeyedTable {
                ctor_table: "Expr::Op",
                key_col: 0,
                cost_table: "OpCost",
                missing_cost: 1_000_000_000,
            },
        );
    exec.run(db).unwrap();

    let selected = db.lookup(root_tbl, &[key0]).unwrap();
    let expected = db
        .lookup(
            op_tbl,
            &[db.base("isa.fast".to_owned()), db.find(x), db.find(y)],
        )
        .expect("isa.fast must be materialized into base");
    assert_eq!(db.find(selected), db.find(expected));
    assert_eq!(db.rows(db.table("ReverseFired").unwrap()).count(), 0);

    // Reject multi-column `keyed_cost` tables at CDSL erase time instead of panicking at runtime.
    let mut bad_cost = tir_cdsl::CheckedProgram::from_source(
        r#"
use std::core::*;
pub enum Expr { Leaf(Int), Op(String, Expr) }
extract egglog Expr => "Expr";
pub let Root: Table<Int, Expr, Merge::Unique>;
pub let MultiCost: Table<(String, Int), Int, Merge::Min>;
pub let Refines: Relation<(Expr, Expr)>;
pub let run = || executable(List(
    extract_refined(
        List(table_keys(Root)),
        List(),
        Refines,
        keyed_cost("Expr::Op", 0, MultiCost, 1000)
    )
));
"#,
    )
    .unwrap();
    let err = bad_cost
        .erase_for_mode(None, tir_cdsl::erase::EraseMode::Program)
        .expect_err("multi-column keyed_cost must be rejected");
    assert!(err.to_string().contains("1 key column"), "got: {err}");

    // Reject local `table_keys` roots containing speculative eq-sort keys.
    let mut bad_local = tir_cdsl::CheckedProgram::from_source(
        r#"
mod ir {
    use std::core::*;
    pub enum Expr { Leaf(Int), Op(String, Expr) }
    extract egglog Expr => "Expr";
}
mod pass {
    use std::core::*;
    use ir::Expr;
    let LocalRoot: Table<Expr, Expr, Merge::Unique>;
    let seed: Rule(() -> LocalRoot(Expr::Leaf(99), Expr::Leaf(99)));
    pub let run = || executable(List(
        saturate(List(seed)),
        extract(List(table_keys(LocalRoot)), List(), default_cost)
    ));
}
"#,
    )
    .unwrap();
    let mut cat_prog = bad_local.clone();
    let cat_ml = cat_prog
        .erase_for_mode(Some("ir"), tir_cdsl::erase::EraseMode::Catalog)
        .unwrap();
    let cat_bundle = cat_ml
        .decls
        .iter()
        .find_map(|d| match d {
            tir_cdsl::erase::MlDecl::ProgramBundle(b) => Some(b),
            _ => None,
        })
        .unwrap();
    let bad_ml = bad_local
        .erase_for_mode(Some("pass"), tir_cdsl::erase::EraseMode::Program)
        .unwrap();
    let bad_bundle = bad_ml
        .decls
        .iter()
        .find_map(|d| match d {
            tir_cdsl::erase::MlDecl::ProgramBundle(b) => Some(b),
            _ => None,
        })
        .unwrap();
    let bad_ruleset = match &bad_bundle.executables[0].steps[0] {
        tir_cdsl::erase::MlStep::Saturate(name) => Box::leak(name.clone().into_boxed_str()),
        other => panic!("unexpected step: {other:?}"),
    };
    let mut bad_engine = EGraph::default();
    let bad_db = bad_engine.database_mut();
    let _ = Program::from_bytes(&cat_bundle.catalog_bytes, bad_db).unwrap();
    let bad_code = Box::leak(bad_bundle.code_bytes.clone().unwrap().into_boxed_slice());
    let bad_exec = tir_egglog::Executable::from_static_local(bad_code, None)
        .saturate(bad_ruleset)
        .extract_with(
            &[tir_egglog::RootSpec::TableKeys("LocalRoot")],
            &[],
            None,
            tir_egglog::CostSpec::Additive(1),
        );
    let err = bad_exec
        .run(bad_db)
        .expect_err("speculative eq-sort local root key must be rejected");
    assert!(
        err.to_string().contains("speculative eq-sort key"),
        "got: {err}"
    );
}

#[test]
fn solve_wcsp_step_solves_pbqp_conflicts_equalities_affinities_and_unsat() {
    let src = r#"
use std::core::*;

pub enum Var { V(Int) }
pub enum Val { R(Int), Spill }
extract egglog Var => "Var";
extract egglog Val => "Val";

pub let Dom: Relation<(Var, Val, Int)>;
pub let Conf: Relation<(Var, Var)>;
pub let VConf: Relation<(Val, Val)>;
pub let EqVar: Relation<(Var, Var)>;
pub let Aff: Relation<(Var, Var, Int)>;
pub let Out: Relation<(Var, Val)>;
pub let Result: Relation<(Int, Int)>;

let setup = || -> Schedule {
    let r: Rule(() -> (
        VConf(Val::R(0), Val::R(0)),
        VConf(Val::R(1), Val::R(1)),
        Dom(Var::V(0), Val::R(0), 0),
        Dom(Var::V(1), Val::R(0), 0),
        Dom(Var::V(1), Val::R(1), 0),
        Dom(Var::V(2), Val::R(0), 0),
        Dom(Var::V(2), Val::R(1), 0),
        Dom(Var::V(2), Val::Spill, 100),
        Dom(Var::V(3), Val::R(0), 0),
        Dom(Var::V(3), Val::R(1), 0),
        Dom(Var::V(3), Val::Spill, 50),
        EqVar(Var::V(0), Var::V(1)),
        Conf(Var::V(0), Var::V(2)),
        Conf(Var::V(0), Var::V(3)),
        Conf(Var::V(2), Var::V(3)),
        Aff(Var::V(2), Var::V(3), 5)
    ));
    Schedule::Once(List(r))
};

let project = || -> Schedule {
    let p_reg<i, r>: Rule(Out(Var::V(i), Val::R(r)) -> Result(i, r));
    let p_sp<i>: Rule(Out(Var::V(i), Val::Spill) -> Result(i, 0 - 1));
    Schedule::Once(List(p_reg, p_sp))
};

pub let run = || executable(List(
    run_schedule(setup()),
    solve_wcsp(Dom, Conf, VConf, EqVar, Aff, Out),
    run_schedule(project())
));
"#;
    let mut checked = tir_cdsl::CheckedProgram::from_source(src).unwrap();
    let ml = checked
        .erase_for_mode(None, tir_cdsl::erase::EraseMode::Program)
        .unwrap();
    let bundle = ml
        .decls
        .iter()
        .find_map(|d| match d {
            tir_cdsl::erase::MlDecl::ProgramBundle(b) => Some(b),
            _ => None,
        })
        .unwrap();
    assert!(matches!(
        &bundle.executables[0].steps[1],
        tir_cdsl::erase::MlStep::SolveWcsp { output, .. } if output == "Out"
    ));

    let code = Box::leak(bundle.code_bytes.clone().unwrap().into_boxed_slice());
    let mut engine = EGraph::default();
    let db = engine.database_mut();
    let _ = Program::from_bytes(&bundle.catalog_bytes, db).unwrap();
    let to_sched = |step: &tir_cdsl::erase::MlStep| match step {
        tir_cdsl::erase::MlStep::Run(tir_cdsl::tegg::IrSchedule::Run(name, 1)) => {
            Schedule::run(name)
        }
        other => panic!("unexpected step: {other:?}"),
    };
    let exec = tir_egglog::Executable::from_static_local(code, None)
        .run_schedule(to_sched(&bundle.executables[0].steps[0]))
        .solve_wcsp(tir_egglog::SolveSpec {
            domain: "Dom",
            conflict: "Conf",
            val_conflict: "VConf",
            equal: "EqVar",
            affinity: "Aff",
            output: "Out",
        })
        .run_schedule(to_sched(&bundle.executables[0].steps[2]));
    exec.run(db).unwrap();

    let table = db.table("Result").unwrap();
    let mut results = std::collections::BTreeMap::new();
    for row in db.rows(table).filter(|r| !r.is_subsumed()) {
        let cells: Vec<_> = row.values().collect();
        let k = db.base_value::<i64>(cells[0]);
        let v = db.base_value::<i64>(cells[1]);
        results.insert(k, v);
    }
    assert_eq!(results[&0], 0, "V(0) pinned to R(0)");
    assert_eq!(results[&1], 0, "V(1) equal to V(0) -> R(0)");
    assert_eq!(results[&2], 1, "V(2) high spill cost -> R(1)");
    assert_eq!(results[&3], -1, "V(3) lower spill cost -> Spill");
}
