use super::{CdclSolver, CdclVerdict, Lit};

#[kani::proof]
#[kani::unwind(1)]
fn solve_assuming_empty() {
    let mut solver = CdclSolver::new();
    let contradiction: bool = kani::any();
    if contradiction {
        solver.add_clause(&[]);
    }
    let verdict = solver.solve_assuming(&[], kani::any());
    kani::cover!(verdict == CdclVerdict::Sat);
    kani::cover!(verdict == CdclVerdict::Unsat);
    assert_eq!(
        verdict,
        if contradiction {
            CdclVerdict::Unsat
        } else {
            CdclVerdict::Sat
        }
    );
}

#[kani::proof]
#[kani::unwind(5)]
fn add_binary_one_variable() {
    let mut solver = CdclSolver::new();
    let x = solver.new_var();
    let [a, b, c, d]: [bool; 4] = kani::any();
    solver.add_binary(Lit::new(x, a), Lit::new(x, b));
    solver.add_binary(Lit::new(x, c), Lit::new(x, d));
    let model = |m: bool| (m != a || m != b) && (m != c || m != d);
    let assigned = solver.value_lit(Lit::pos(x));
    kani::cover!(solver.unsat);
    kani::cover!(!solver.unsat && assigned.is_some());
    kani::cover!(!solver.unsat && assigned.is_none());
    let m: bool = kani::any();
    assert_eq!(model(m), !solver.unsat && assigned.is_none_or(|v| v == m));
}

#[kani::proof]
#[kani::unwind(5)]
fn add_binary_fixed_variable() {
    let mut solver = CdclSolver::new();
    let x = solver.new_var();
    let y = solver.new_var();
    let [a, b, c, d]: [bool; 4] = kani::any();
    let u: bool = kani::any();
    let unit = Lit::new(x, u);
    solver.add_binary(unit, unit);
    solver.add_binary(Lit::new(x, a), Lit::new(y, b));
    solver.add_binary(Lit::new(y, c), Lit::new(x, d));

    let assigned_x = solver.value_lit(Lit::pos(x));
    let assigned_y = solver.value_lit(Lit::pos(y));
    kani::cover!(solver.unsat);
    kani::cover!(!solver.unsat && assigned_y.is_some());
    kani::cover!(!solver.unsat && assigned_y.is_none());
    let (p, q): (bool, bool) = kani::any();
    let model = p != u && (p != a || q != b) && (q != c || p != d);
    assert_eq!(
        model,
        !solver.unsat && assigned_x.is_none_or(|v| v == p) && assigned_y.is_none_or(|v| v == q)
    );
}
