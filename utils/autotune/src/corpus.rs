//! Functional branch-outcome collection over executable C corpora or pre-recorded
//! CSV edge profiles. Held-out benchmarks (`coremark`, `sqlite`) are always excluded.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use crate::NUM_FEATURES;
use crate::lbfgs::BranchSample;

const HELD_OUT_BENCHMARKS: &[&str] = &["coremark", "sqlite"];

/// Returns `true` if `path` belongs to a held-out benchmark suite and must not
/// be used as training data.
pub fn is_held_out(path: &Path) -> bool {
    let lower = path.to_string_lossy().to_ascii_lowercase();
    HELD_OUT_BENCHMARKS.iter().any(|name| lower.contains(name))
}

/// Load branch samples from a CSV file with 10 columns per non-comment line:
/// `f0,f1,f2,f3,f4,f5,f6,f7,taken,not_taken`.
pub fn load_csv_samples(path: &Path) -> Result<Vec<BranchSample>, String> {
    let content = fs::read_to_string(path)
        .map_err(|e| format!("failed to read '{}': {e}", path.display()))?;
    let mut out = Vec::new();
    for (lineno, raw) in content.lines().enumerate() {
        let line = raw.trim();
        if line.is_empty() || line.starts_with('#') || line.starts_with("f0") {
            continue;
        }
        let cols: Vec<&str> = line.split(',').map(str::trim).collect();
        if cols.len() != NUM_FEATURES + 2 {
            return Err(format!(
                "{}:{}: expected {} columns, found {}",
                path.display(),
                lineno + 1,
                NUM_FEATURES + 2,
                cols.len()
            ));
        }
        let mut features = [0.0; NUM_FEATURES];
        for (j, col) in cols[..NUM_FEATURES].iter().enumerate() {
            features[j] = col.parse::<f64>().map_err(|e| {
                format!(
                    "{}:{}: invalid feature {j} '{col}': {e}",
                    path.display(),
                    lineno + 1
                )
            })?;
        }
        let taken = cols[NUM_FEATURES].parse::<u64>().map_err(|e| {
            format!(
                "{}:{}: invalid taken count: {e}",
                path.display(),
                lineno + 1
            )
        })?;
        let not_taken = cols[NUM_FEATURES + 1].parse::<u64>().map_err(|e| {
            format!(
                "{}:{}: invalid not_taken count: {e}",
                path.display(),
                lineno + 1
            )
        })?;
        out.push(BranchSample {
            features,
            taken,
            not_taken,
        });
    }
    Ok(out)
}

/// Collect dynamic branch outcomes from executable `.c` files in `corpus_dir`
/// using host `cc --coverage` + `gcov -b -t` (no hardware performance counters).
pub fn collect_corpus_samples(
    corpus_dir: &Path,
    max_files: usize,
) -> Result<(Vec<BranchSample>, usize), String> {
    let mut c_files = Vec::new();
    walk_c_files(corpus_dir, &mut c_files)?;
    c_files.sort();
    c_files.retain(|p| !is_held_out(p));
    if max_files > 0 && c_files.len() > max_files {
        c_files.truncate(max_files);
    }

    let tmp_root = std::env::temp_dir().join(format!("tir-autotune-{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp_root);
    fs::create_dir_all(&tmp_root)
        .map_err(|e| format!("failed to create scratch dir '{}': {e}", tmp_root.display()))?;

    let mut samples = Vec::new();
    let mut executed_files = 0usize;
    for (idx, src) in c_files.iter().enumerate() {
        let case_dir = tmp_root.join(format!("case_{idx}"));
        if fs::create_dir_all(&case_dir).is_err() {
            continue;
        }
        if let Some(mut case_samples) = profile_single_c_file(src, &case_dir)
            && !case_samples.is_empty()
        {
            executed_files += 1;
            samples.append(&mut case_samples);
        }
        let _ = fs::remove_dir_all(&case_dir);
    }
    let _ = fs::remove_dir_all(&tmp_root);
    Ok((samples, executed_files))
}

fn walk_c_files(dir: &Path, out: &mut Vec<PathBuf>) -> Result<(), String> {
    let entries =
        fs::read_dir(dir).map_err(|e| format!("failed to read '{}': {e}", dir.display()))?;
    for entry in entries {
        let entry = entry.map_err(|e| format!("dir entry error: {e}"))?;
        let path = entry.path();
        if path.is_dir() {
            walk_c_files(&path, out)?;
        } else if path.extension().and_then(|e| e.to_str()) == Some("c") {
            out.push(path);
        }
    }
    Ok(())
}

fn profile_single_c_file(src: &Path, case_dir: &Path) -> Option<Vec<BranchSample>> {
    let source_text = fs::read_to_string(src).ok()?;
    let lines: Vec<&str> = source_text.lines().collect();
    let bin = case_dir.join("prog");

    let compile = Command::new("cc")
        .args(["-O1", "--coverage", "-w"])
        .arg(src)
        .arg("-o")
        .arg(&bin)
        .current_dir(case_dir)
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .status()
        .ok()?;
    if !compile.success() {
        return None;
    }

    let run = Command::new(&bin)
        .current_dir(case_dir)
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .status()
        .ok()?;
    if !run.success() {
        return None;
    }

    let gcda = fs::read_dir(case_dir)
        .ok()?
        .filter_map(Result::ok)
        .map(|e| e.path())
        .find(|p| p.extension().and_then(|e| e.to_str()) == Some("gcda"))?;

    let gcov = Command::new("gcov")
        .args(["-b", "-c", "-t"])
        .arg(&gcda)
        .current_dir(case_dir)
        .stderr(Stdio::null())
        .output()
        .ok()?;
    if !gcov.status.success() {
        return None;
    }
    let report = String::from_utf8_lossy(&gcov.stdout);
    Some(parse_gcov_branches(&report, &lines))
}

fn parse_gcov_branches(gcov_text: &str, source_lines: &[&str]) -> Vec<BranchSample> {
    let mut samples = Vec::new();
    let mut cur_line: usize = 0;
    let mut pending: Vec<(u64, bool)> = Vec::new();

    let flush_line = |line_no: usize,
                      entries: &mut Vec<(u64, bool)>,
                      out: &mut Vec<BranchSample>| {
        if entries.len() >= 2 && line_no > 0 && line_no <= source_lines.len() {
            let text = source_lines[line_no - 1].trim();
            let (c0, fall0) = entries[0];
            let (c1, _fall1) = entries[1];
            if c0 + c1 > 0 {
                let (c_fall, c_taken) = if fall0 { (c0, c1) } else { (c1, c0) };
                let (f_fall, f_taken) = extract_edge_pair_features(text, source_lines, line_no - 1);
                out.push(BranchSample {
                    features: f_fall,
                    taken: c_fall,
                    not_taken: c_taken,
                });
                out.push(BranchSample {
                    features: f_taken,
                    taken: c_taken,
                    not_taken: c_fall,
                });
            }
        }
        entries.clear();
    };

    for raw in gcov_text.lines() {
        let trimmed = raw.trim();
        if let Some(rest) = trimmed.strip_prefix("branch ") {
            if let Some(taken_part) = rest.split("taken ").nth(1)
                && let Some(tok) = taken_part.split_whitespace().next()
                && let Ok(cnt) = tok.parse::<u64>()
            {
                let is_fall = rest.contains("(fallthrough)");
                pending.push((cnt, is_fall));
            }
            continue;
        }
        // Source lines have the form `<count>:<lineno>:<code>`.
        let mut parts = raw.splitn(3, ':');
        if let (Some(_cnt), Some(ln_str), Some(_code)) = (parts.next(), parts.next(), parts.next())
            && let Ok(ln) = ln_str.trim().parse::<usize>()
        {
            flush_line(cur_line, &mut pending, &mut samples);
            cur_line = ln;
        }
    }
    flush_line(cur_line, &mut pending, &mut samples);
    samples
}

fn extract_edge_pair_features(
    line: &str,
    all_lines: &[&str],
    idx: usize,
) -> ([f64; NUM_FEATURES], [f64; NUM_FEATURES]) {
    let mut f_fall = [0.0; NUM_FEATURES];
    let mut f_taken = [0.0; NUM_FEATURES];
    f_fall[0] = 1.0;
    f_taken[0] = 1.0;
    // Slot features: 5 = fallthrough, 6 = taken branch.
    f_fall[5] = 1.0;
    f_taken[6] = 1.0;

    let is_loop = line.starts_with("for ")
        || line.starts_with("for(")
        || line.starts_with("while ")
        || line.starts_with("while(")
        || line.contains("} while");
    if is_loop {
        // Fallthrough enters/continues the loop body; branch exits the loop.
        f_fall[1] = 1.0;
        f_taken[2] = 1.0;
        return (f_fall, f_taken);
    }

    let body_window: String = all_lines
        .iter()
        .skip(idx)
        .take(3)
        .copied()
        .collect::<Vec<_>>()
        .join(" ");
    if body_window.contains("break;") || body_window.contains("goto ") {
        f_fall[2] = 1.0;
    }
    if body_window.contains("return ") || body_window.contains("return;") {
        f_fall[3] = 1.0;
    }
    if body_window.contains("abort")
        || body_window.contains("exit")
        || (body_window.contains('(') && !line.starts_with("if"))
    {
        f_fall[4] = 1.0;
    }
    (f_fall, f_taken)
}
