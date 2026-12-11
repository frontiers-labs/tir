use crate::node::Table;
use crate::ops::{egraph, refine as refine_ops, table as table_ops};
use crate::types::{Error, Pattern};

/// Forks an isolated child scope from `base`.
///
/// Local equalities, refinements, and saturated facts added to the child scope
/// never leak back into `base`.
pub fn fork(base: &Table) -> Table {
    base.clone()
}

/// Assumes a local equality `a == b` inside `scope`.
#[inline]
pub fn assume_eq(scope: &mut Table, a: u32, b: u32) -> u32 {
    table_ops::union(scope, a, b)
}

/// Assumes a local directed refinement `spec ⊒ refined` inside `scope`.
#[inline]
pub fn assume_refines(scope: &mut Table, spec: u32, refined: u32) -> bool {
    refine_ops::refine(scope, spec, refined)
}

/// Runs `f` inside an isolated child scope forked from `base` and discards local facts on return.
pub fn with_scope<R, F>(base: &Table, f: F) -> Result<R, Error>
where
    F: FnOnce(&mut Table) -> Result<R, Error>,
{
    let mut child = fork(base);
    f(&mut child)
}

/// Inductive loop-carried hypothesis prover (TIR `scf.loop` constant induction).
///
/// Given `hypotheses` of `(port, init, backedge)` triples, iteratively:
/// 1. Forks `base` into a child scope and assumes `port == init` for all surviving triples.
/// 2. Saturates the child scope under `patterns`.
/// 3. Refutes any triple whose `backedge` does not equal `init` in the child scope.
/// 4. Repeats until no remaining hypothesis is refuted, then commits surviving
///    `(port, init)` equalities to `base` and rebuilds.
///
/// Returns the surviving `(port, init)` pairs committed to `base`.
pub fn prove_inductive(
    base: &mut Table,
    hypotheses: &[(u32, u32, u32)],
    patterns: &[Pattern],
    max_iters: usize,
) -> Result<Vec<(u32, u32)>, Error> {
    table_ops::rebuild(base)?;
    let mut surviving: Vec<(u32, u32, u32)> = hypotheses.to_vec();

    loop {
        if surviving.is_empty() {
            return Ok(Vec::new());
        }
        let mut child = fork(base);
        for &(port, init, _) in &surviving {
            assume_eq(&mut child, port, init);
        }
        egraph::saturate(&mut child, patterns, max_iters)?;

        let prev_len = surviving.len();
        surviving.retain(|&(_, init, backedge)| {
            table_ops::find(&child, backedge) == table_ops::find(&child, init)
        });
        if surviving.len() == prev_len {
            break;
        }
    }

    let proved: Vec<(u32, u32)> = surviving
        .into_iter()
        .map(|(port, init, _)| (port, init))
        .collect();
    for &(port, init) in &proved {
        table_ops::union(base, port, init);
    }
    if !proved.is_empty() {
        table_ops::rebuild(base)?;
    }
    Ok(proved)
}
