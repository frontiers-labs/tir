//! Zero-dependency offline fitter for TIR's static branch probability model
//! (`core/defs/passes/branch_prob.glog`).
//!
//! Collects functional taken/not-taken branch outcomes from an executable C
//! corpus or CSV profile (strictly holding out CoreMark and SQLite), fits
//! L2-regularized logistic regression coefficients via pure-Rust L-BFGS, and
//! emits fixed-point weights directly into `core/defs/passes/branch_prob.glog`.

pub mod corpus;
pub mod emit;
pub mod lbfgs;

/// Number of structural CFG edge features modeled in `branch_prob.glog`.
pub const NUM_FEATURES: usize = 8;

#[cfg(test)]
mod tests {
    use super::corpus::is_held_out;
    use super::emit::render_branch_prob_glog;
    use super::lbfgs::{BranchSample, fit_branch_weights, mean_cross_entropy};
    use std::path::Path;

    #[test]
    fn lbfgs_recovers_logistic_weights_and_improves_cross_entropy() {
        // Synthetic ground-truth weights in log-odds units.
        let true_w = [0.1, 2.4, -1.8, -0.9, -0.4, 0.5, -0.5, 2.0];
        let mut samples = Vec::new();
        let mut state: u64 = 0x1234_5678_9abc_def0;
        let mut next_u64 = || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state
        };

        for _ in 0..400 {
            let mut f = [0.0; 8];
            f[0] = 1.0;
            for slot in f.iter_mut().skip(1) {
                *slot = if next_u64() % 3 == 0 { 1.0 } else { 0.0 };
            }
            let z: f64 = f.iter().zip(&true_w).map(|(x, w)| x * w).sum();
            let p = 1.0 / (1.0 + (-z).exp());
            let total = 200u64;
            let taken = ((total as f64) * p).round() as u64;
            samples.push(BranchSample {
                features: f,
                taken,
                not_taken: total - taken,
            });
        }

        let report = fit_branch_weights(&samples, 1e-4, 200);
        assert!(
            report.fitted_val_nll <= report.initial_val_nll,
            "expected fitted validation NLL ({}) <= initial ({})",
            report.fitted_val_nll,
            report.initial_val_nll
        );
        let oracle_nll = mean_cross_entropy(&samples, &true_w);
        assert!(
            (report.fitted_train_nll - oracle_nll).abs() < 0.02,
            "expected fitted train NLL ({}) close to oracle ({})",
            report.fitted_train_nll,
            oracle_nll
        );
        for (j, (&got, &want)) in report.weights_f64.iter().zip(&true_w).enumerate() {
            assert!(
                (got - want).abs() < 0.25,
                "feature {j}: fitted {got:.3} too far from ground truth {want:.3}"
            );
        }

        let rendered = render_branch_prob_glog(&report.weights_fixed);
        assert!(rendered.contains("merge_policy(static_score, Merge::Sum);"));
        for (j, &w) in report.weights_fixed.iter().enumerate() {
            assert!(rendered.contains(&format!("feat_weight({j}, {w})")));
        }
    }

    #[test]
    fn held_out_benchmarks_are_never_used_for_training() {
        assert!(is_held_out(Path::new("/tmp/coremark/core_list_join.c")));
        assert!(is_held_out(Path::new("benchmarks/SQLite/sqlite3.c")));
        assert!(!is_held_out(Path::new(
            "gcc.c-torture/execute/20000112-1.c"
        )));
    }
}
