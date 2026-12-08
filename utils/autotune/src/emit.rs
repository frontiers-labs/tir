//! Render updated fixed-point static branch probability weights into
//! `core/defs/passes/branch_prob.glog`.

use crate::NUM_FEATURES;

/// Generate the complete `core/defs/passes/branch_prob.glog` file for `weights`.
pub fn render_branch_prob_glog(weights: &[i64; NUM_FEATURES]) -> String {
    format!(
        "// Target-independent static branch probability model (log-odds in fixed-point\n\
         // hundredths, summed per CFG edge via `Merge::Sum`).\n\
         //\n\
         // Features are structural CFG/IR properties (independent of target ISA):\n\
         //   0 = bias (base prior)\n\
         //   1 = loop backedge (dst dominates src)\n\
         //   2 = loop exit (src in loop, dst outside loop)\n\
         //   3 = return target (dst ends with return)\n\
         //   4 = call block (dst contains a call)\n\
         //   5 = fallthrough / default successor (edge slot 1)\n\
         //   6 = taken branch target (edge slot 0)\n\
         //   7 = self-loop edge (src == dst)\n\
         //\n\
         // Coefficients are updated offline by `cargo xtask tune` (`utils/autotune`).\n\
         \n\
         use std::{{Nat, Int, Merge, Pass, merge_policy, run_once}};\n\
         \n\
         // Input feature incidence: `(edge_id, feature_id)`.\n\
         pub let edge_feat(e: Nat, feat: Nat): Prop;\n\
         // Optional PGO override: `(edge_id, weight)` (takes precedence over static score).\n\
         pub let pgo_weight(e: Nat, w: Int): Prop;\n\
         \n\
         // Static log-odds score per edge (accumulated by `Merge::Sum`).\n\
         pub let static_score(e: Nat): Int;\n\
         // Feature weight table `(feat, coeff)` populated by rules below.\n\
         pub let feat_weight(feat: Nat, coeff: Int): Prop;\n\
         \n\
         pub let init_weights = |e: Nat, f: Nat| {{\n\
             Rewrite::InferCond(\n\
                 edge_feat(e, f),\n\
                 feat_weight(0, {w0})\n\
                     && feat_weight(1, {w1})\n\
                     && feat_weight(2, {w2})\n\
                     && feat_weight(3, {w3})\n\
                     && feat_weight(4, {w4})\n\
                     && feat_weight(5, {w5})\n\
                     && feat_weight(6, {w6})\n\
                     && feat_weight(7, {w7}),\n\
             )\n\
         }};\n\
         \n\
         pub let accum_score = |e: Nat, f: Nat, w: Int| {{\n\
             Rewrite::InferCond(edge_feat(e, f) && feat_weight(f, w), static_score(e) == w)\n\
         }};\n\
         \n\
         pub fn run() -> Pass<()> {{\n\
             merge_policy(static_score, Merge::Sum);\n\
             run_once([init_weights]);\n\
             run_once([accum_score])\n\
         }}\n",
        w0 = weights[0],
        w1 = weights[1],
        w2 = weights[2],
        w3 = weights[3],
        w4 = weights[4],
        w5 = weights[5],
        w6 = weights[6],
        w7 = weights[7],
    )
}
