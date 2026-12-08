//! Pure-Rust L-BFGS optimizer for L2-regularized logistic regression over
//! structural CFG branch features (zero external dependencies).

use crate::NUM_FEATURES;

/// One observed CFG edge with its structural feature vector and dynamic counts.
#[derive(Clone, Copy, Debug)]
pub struct BranchSample {
    pub features: [f64; NUM_FEATURES],
    pub taken: u64,
    pub not_taken: u64,
}

/// Summary of an offline branch-probability fit.
#[derive(Clone, Debug)]
pub struct FitReport {
    pub train_samples: usize,
    pub val_samples: usize,
    pub initial_train_nll: f64,
    pub fitted_train_nll: f64,
    pub initial_val_nll: f64,
    pub fitted_val_nll: f64,
    pub weights_f64: [f64; NUM_FEATURES],
    pub weights_fixed: [i64; NUM_FEATURES],
    pub iterations: usize,
}

/// Default prior weights (in hundredths of log-odds) matching `branch_prob.glog`.
pub const DEFAULT_WEIGHTS_FIXED: [i64; NUM_FEATURES] = [0, 220, -160, -80, -30, 40, -40, 250];

#[inline]
fn sigmoid(z: f64) -> f64 {
    if z >= 0.0 {
        let e = (-z).exp();
        1.0 / (1.0 + e)
    } else {
        let e = z.exp();
        e / (1.0 + e)
    }
}

#[inline]
fn log1p_exp(z: f64) -> f64 {
    if z > 35.0 {
        z
    } else if z < -35.0 {
        z.exp()
    } else {
        (1.0 + z.exp()).ln()
    }
}

/// Average per-site binary cross-entropy (nats), weighting each static branch
/// site equally by its empirical taken rate `taken / (taken + not_taken)` so a
/// single high-trip-count loop cannot drown out the rest of the corpus.
pub fn mean_cross_entropy(samples: &[BranchSample], w: &[f64; NUM_FEATURES]) -> f64 {
    let mut count = 0.0;
    let mut total_loss = 0.0;
    for s in samples {
        let n = (s.taken + s.not_taken) as f64;
        if n <= 0.0 {
            continue;
        }
        let y = (s.taken as f64) / n;
        let z = dot(w, &s.features);
        total_loss += log1p_exp(z) - y * z;
        count += 1.0;
    }
    if count <= 0.0 {
        0.0
    } else {
        total_loss / count
    }
}

fn objective_and_grad(
    samples: &[BranchSample],
    w: &[f64; NUM_FEATURES],
    l2_lambda: f64,
) -> (f64, [f64; NUM_FEATURES]) {
    let mut count = 0.0;
    let mut loss = 0.0;
    let mut grad = [0.0; NUM_FEATURES];

    for s in samples {
        let n = (s.taken + s.not_taken) as f64;
        if n <= 0.0 {
            continue;
        }
        let y = (s.taken as f64) / n;
        let z = dot(w, &s.features);
        let p = sigmoid(z);
        loss += log1p_exp(z) - y * z;
        let diff = p - y;
        for j in 0..NUM_FEATURES {
            grad[j] += diff * s.features[j];
        }
        count += 1.0;
    }

    if count > 0.0 {
        let inv = 1.0 / count;
        loss *= inv;
        for g in &mut grad {
            *g *= inv;
        }
    }

    // L2 regularization on non-bias features (`1..NUM_FEATURES`).
    for j in 1..NUM_FEATURES {
        loss += 0.5 * l2_lambda * w[j] * w[j];
        grad[j] += l2_lambda * w[j];
    }
    (loss, grad)
}

#[inline]
fn dot(a: &[f64; NUM_FEATURES], b: &[f64; NUM_FEATURES]) -> f64 {
    let mut sum = 0.0;
    for j in 0..NUM_FEATURES {
        sum += a[j] * b[j];
    }
    sum
}

fn lbfgs_direction(
    grad: &[f64; NUM_FEATURES],
    s_hist: &[[f64; NUM_FEATURES]],
    y_hist: &[[f64; NUM_FEATURES]],
    rho_hist: &[f64],
) -> [f64; NUM_FEATURES] {
    let m = s_hist.len();
    let mut q = *grad;
    let mut alpha = vec![0.0; m];

    for i in (0..m).rev() {
        alpha[i] = rho_hist[i] * dot(&s_hist[i], &q);
        for j in 0..NUM_FEATURES {
            q[j] -= alpha[i] * y_hist[i][j];
        }
    }

    let gamma = if m > 0 {
        let sy = dot(&s_hist[m - 1], &y_hist[m - 1]);
        let yy = dot(&y_hist[m - 1], &y_hist[m - 1]);
        if yy > 1e-18 {
            (sy / yy).clamp(1e-6, 1e6)
        } else {
            1.0
        }
    } else {
        1.0
    };

    let mut r = [0.0; NUM_FEATURES];
    for j in 0..NUM_FEATURES {
        r[j] = gamma * q[j];
    }

    for i in 0..m {
        let beta = rho_hist[i] * dot(&y_hist[i], &r);
        let scale = alpha[i] - beta;
        for j in 0..NUM_FEATURES {
            r[j] += s_hist[i][j] * scale;
        }
    }

    // Descent direction is `-r`.
    for v in &mut r {
        *v = -*v;
    }
    r
}

/// Fit L2-regularized logistic regression weights using pure-Rust L-BFGS.
pub fn fit_branch_weights(samples: &[BranchSample], l2_lambda: f64, max_iters: usize) -> FitReport {
    let mut train = Vec::new();
    let mut val = Vec::new();
    if samples.len() >= 10 {
        for (idx, &s) in samples.iter().enumerate() {
            if idx % 5 == 0 {
                val.push(s);
            } else {
                train.push(s);
            }
        }
    } else {
        train.extend_from_slice(samples);
        val.extend_from_slice(samples);
    }

    let mut init_w = [0.0; NUM_FEATURES];
    for j in 0..NUM_FEATURES {
        init_w[j] = DEFAULT_WEIGHTS_FIXED[j] as f64 / 100.0;
    }
    let initial_train_nll = mean_cross_entropy(&train, &init_w);
    let initial_val_nll = mean_cross_entropy(&val, &init_w);

    let mut w = [0.0; NUM_FEATURES];
    let (mut f, mut g) = objective_and_grad(&train, &w, l2_lambda);

    const HISTORY: usize = 10;
    let mut s_hist: Vec<[f64; NUM_FEATURES]> = Vec::with_capacity(HISTORY);
    let mut y_hist: Vec<[f64; NUM_FEATURES]> = Vec::with_capacity(HISTORY);
    let mut rho_hist: Vec<f64> = Vec::with_capacity(HISTORY);

    let mut iters = 0usize;
    for iter in 0..max_iters {
        iters = iter + 1;
        let gnorm = dot(&g, &g).sqrt();
        if gnorm < 1e-8 {
            break;
        }

        let mut dir = lbfgs_direction(&g, &s_hist, &y_hist, &rho_hist);
        let mut dg = dot(&dir, &g);
        if dg >= 0.0 {
            // Reset curvature history if non-descent direction occurs.
            s_hist.clear();
            y_hist.clear();
            rho_hist.clear();
            for j in 0..NUM_FEATURES {
                dir[j] = -g[j];
            }
            dg = -dot(&g, &g);
        }

        // Backtracking Armijo line search.
        let mut step = 1.0;
        let c1 = 1e-4;
        let mut next_w = w;
        let mut next_f = f;
        let mut next_g = g;
        let mut accepted = false;
        for _ in 0..32 {
            for j in 0..NUM_FEATURES {
                next_w[j] = w[j] + step * dir[j];
            }
            let (cand_f, cand_g) = objective_and_grad(&train, &next_w, l2_lambda);
            if cand_f <= f + c1 * step * dg {
                next_f = cand_f;
                next_g = cand_g;
                accepted = true;
                break;
            }
            step *= 0.5;
        }
        if !accepted {
            break;
        }

        let mut s_vec = [0.0; NUM_FEATURES];
        let mut y_vec = [0.0; NUM_FEATURES];
        for j in 0..NUM_FEATURES {
            s_vec[j] = next_w[j] - w[j];
            y_vec[j] = next_g[j] - g[j];
        }
        let sy = dot(&s_vec, &y_vec);
        if sy > 1e-12 {
            if s_hist.len() == HISTORY {
                s_hist.remove(0);
                y_hist.remove(0);
                rho_hist.remove(0);
            }
            s_hist.push(s_vec);
            y_hist.push(y_vec);
            rho_hist.push(1.0 / sy);
        }

        let delta = (f - next_f).abs();
        w = next_w;
        f = next_f;
        g = next_g;
        if delta < 1e-12 {
            break;
        }
    }

    let mut weights_fixed = [0i64; NUM_FEATURES];
    for j in 0..NUM_FEATURES {
        weights_fixed[j] = (w[j] * 100.0).round().clamp(-500.0, 500.0) as i64;
    }

    let mut rounded_w = [0.0; NUM_FEATURES];
    for j in 0..NUM_FEATURES {
        rounded_w[j] = weights_fixed[j] as f64 / 100.0;
    }
    let fitted_train_nll = mean_cross_entropy(&train, &rounded_w);
    let fitted_val_nll = mean_cross_entropy(&val, &rounded_w);

    FitReport {
        train_samples: train.len(),
        val_samples: val.len(),
        initial_train_nll,
        fitted_train_nll,
        initial_val_nll,
        fitted_val_nll,
        weights_f64: w,
        weights_fixed,
        iterations: iters,
    }
}
