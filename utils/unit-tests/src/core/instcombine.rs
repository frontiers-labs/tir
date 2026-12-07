//! InstCombine as a round of the mid-end pipeline: what it extracts from its
//! own output must leave that output alone.

use tir::{func::FuncOp, Operation, PassManager};

use super::fixtures;

// Functions that need the same labels at different types and in different
// orders, so whichever runs first the pass has met labels the next one
// needs, in an order that function would not have met them in.
const SHARED_LABELS: [&str; 4] = [
    r#"  %f0 = func.func("telescope", !i32, {
  ^bb0(%x: !i32, %y: !i32, %z: !i32):
    %a = builtin.subi(%x, %y, none, none) : !i32
    %b = builtin.subi(%y, %z, none, none) : !i32
    %result = builtin.addi(%a, %b, none, none) : !i32
    func.return(some(%result), [])
  }) : !fn<(!i32, !i32, !i32) -> !i32>
"#,
    r#"  %f1 = func.func("scaled", !i64, {
  ^bb0(%x: !i64, %y: !i64):
    %one = builtin.constant(1) : !i64
    %four = builtin.constant(4) : !i64
    %scale = builtin.muli(%one, %four) : !i64
    %wide = builtin.muli(%x, %scale) : !i64
    %sum = builtin.addi(%wide, %y, none, none) : !i64
    %back = builtin.subi(%sum, %y, none, none) : !i64
    func.return(some(%back), [])
  }) : !fn<(!i64, !i64) -> !i64>
"#,
    r#"  %f2 = func.func("mixed", !i32, {
  ^bb0(%x: !i32, %w: !i64):
    %narrow = builtin.trunci(%w) : !i32
    %again = builtin.trunci(%w) : !i32
    %sum = builtin.addi(%narrow, %x, none, none) : !i32
    %swapped = builtin.addi(%x, %again, none, none) : !i32
    %both = builtin.muli(%sum, %swapped) : !i32
    %zero = builtin.constant(0) : !i32
    %kept = builtin.addi(%both, %zero, none, none) : !i32
    func.return(some(%kept), [])
  }) : !fn<(!i32, !i64) -> !i32>
"#,
    r#"  %f3 = func.func("masked", !i8, {
  ^bb0(%x: !i8, %y: !i8):
    %both = builtin.andi(%x, %y) : !i8
    %either = builtin.ori(%x, %y) : !i8
    %diff = builtin.xori(%both, %either) : !i8
    %sum = builtin.addi(%diff, %both, none, none) : !i8
    %back = builtin.subi(%sum, %both, none, none) : !i8
    func.return(some(%back), [])
  }) : !fn<(!i8, !i8) -> !i8>
"#,
];

// `text` with its values renamed in the order they first appear: a value's
// printed name is its id, which says where in the module it was minted.
fn renamed(text: &str) -> String {
    let mut names: Vec<&str> = Vec::new();
    let mut out = String::new();
    let mut rest = text;
    while let Some(at) = rest.find('%') {
        let digits = rest[at + 1..]
            .find(|c: char| !c.is_ascii_digit())
            .unwrap_or(rest.len() - at - 1);
        let name = &rest[at + 1..at + 1 + digits];
        let known = names.iter().position(|seen| *seen == name);
        let index = known.unwrap_or_else(|| {
            names.push(name);
            names.len() - 1
        });
        out.push_str(&rest[..at]);
        out.push_str(&format!("%{index}"));
        rest = &rest[at + 1 + digits..];
    }
    out + rest
}

// `SHARED_LABELS` after instcombine with the module's functions in `order`
// and `workers` at once: the module as printed, and each function by name
// with its values renamed.
fn simplified(order: [usize; 4], workers: usize) -> (String, Vec<String>) {
    let functions: String = order.iter().map(|&at| SHARED_LABELS[at]).collect();
    let (context, module) = fixtures::parse(&format!("module {{\n{functions}  module_end\n}}"));
    let mut pm = PassManager::new();
    pm.set_workers(workers);
    pm.nest::<FuncOp>()
        .add_pass(tir::passes::RestructureNodesPass::new())
        .add_pass(tir::passes::InstCombineNodesPass::new());
    pm.run(&context, module.id())
        .expect("the functions simplify");
    let print = |op: &dyn Fn(&mut tir::IRFormatter<'_>)| {
        let mut out = String::new();
        op(&mut tir::IRFormatter::new(&mut out));
        out
    };
    let mut functions: Vec<String> = fixtures::module_ops(&context, module.id())
        .into_iter()
        .filter_map(|op| context.get_op(op).as_op::<FuncOp>())
        .map(|function| {
            renamed(&print(&|fmt| {
                tir::print_ir(&function, &context, fmt).unwrap()
            }))
        })
        .collect();
    functions.sort();
    let module = print(&|fmt| tir::print_ir(&module, &context, fmt).unwrap());
    (module, functions)
}

#[test]
fn a_function_simplifies_alike_wherever_it_comes_and_however_many_run_at_once() {
    let (_, alone) = simplified([0, 1, 2, 3], 1);
    assert_eq!(alone.len(), 4);
    for order in [[0, 1, 2, 3], [3, 2, 1, 0], [2, 0, 3, 1]] {
        let (module, functions) = simplified(order, 1);
        assert_eq!(functions, alone, "{order:?}");
        for workers in [2, 4] {
            assert_eq!(
                simplified(order, workers),
                (module.clone(), functions.clone())
            );
        }
    }
}
