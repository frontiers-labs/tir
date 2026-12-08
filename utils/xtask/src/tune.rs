use std::fs;
use std::path::{Path, PathBuf};

use clap::Args;

const DEFAULT_CORPUS_REL: &str = "target/test-suites/gcc/gcc/testsuite/gcc.c-torture/execute";
const DEFAULT_OUTPUT_REL: &str = "core/defs/passes/branch_prob.glog";

#[derive(Args)]
pub struct Options {
    /// Directory of executable C programs to profile (held-out benchmarks excluded).
    #[arg(long)]
    corpus: Option<PathBuf>,
    /// Pre-recorded CSV branch edge profile (`f0..f7,taken,not_taken`).
    #[arg(long, conflicts_with = "corpus")]
    profile: Option<PathBuf>,
    /// Maximum number of C files to profile from `--corpus` (0 = unlimited).
    #[arg(long, default_value_t = 200)]
    max_files: usize,
    /// L2 regularization strength for logistic regression.
    #[arg(long, default_value_t = 1e-2)]
    lambda: f64,
    /// Output Graphlog file path (defaults to `core/defs/passes/branch_prob.glog`).
    #[arg(long)]
    output: Option<PathBuf>,
    /// Fit and report metrics without modifying the output `.glog` file.
    #[arg(long)]
    dry_run: bool,
}

pub fn run(root: &Path, opts: Options) -> anyhow::Result<()> {
    let samples = if let Some(ref csv_path) = opts.profile {
        tir_autotune::corpus::load_csv_samples(csv_path).map_err(|e| anyhow::anyhow!(e))?
    } else {
        let corpus_dir = opts
            .corpus
            .clone()
            .unwrap_or_else(|| root.join(DEFAULT_CORPUS_REL));
        anyhow::ensure!(
            corpus_dir.is_dir(),
            "branch-probability corpus directory '{}' does not exist (pass --corpus <dir> or --profile <csv>)",
            corpus_dir.display()
        );
        let (samples, files) =
            tir_autotune::corpus::collect_corpus_samples(&corpus_dir, opts.max_files)
                .map_err(|e| anyhow::anyhow!(e))?;
        println!(
            "autotune: profiled {files} C files -> {} branch edge observations",
            samples.len()
        );
        samples
    };

    anyhow::ensure!(
        !samples.is_empty(),
        "autotune: collected zero branch samples"
    );

    let report = tir_autotune::lbfgs::fit_branch_weights(&samples, opts.lambda, 250);
    println!(
        "autotune: train={} val={} iters={}",
        report.train_samples, report.val_samples, report.iterations
    );
    println!(
        "autotune: train cross-entropy {:.4} -> {:.4} nats",
        report.initial_train_nll, report.fitted_train_nll
    );
    println!(
        "autotune: val   cross-entropy {:.4} -> {:.4} nats",
        report.initial_val_nll, report.fitted_val_nll
    );
    println!("autotune: fixed-point weights = {:?}", report.weights_fixed);

    if opts.dry_run {
        return Ok(());
    }

    anyhow::ensure!(
        report.fitted_val_nll <= report.initial_val_nll,
        "autotune: fitted validation cross-entropy ({:.4}) did not improve over prior ({:.4}); refusing to overwrite",
        report.fitted_val_nll,
        report.initial_val_nll
    );

    let out_path = opts.output.unwrap_or_else(|| root.join(DEFAULT_OUTPUT_REL));
    let rendered = tir_autotune::emit::render_branch_prob_glog(&report.weights_fixed);
    fs::write(&out_path, rendered)?;
    println!("autotune: wrote {}", out_path.display());
    Ok(())
}
