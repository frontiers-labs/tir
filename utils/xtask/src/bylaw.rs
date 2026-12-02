use std::path::Path;

use anyhow::{bail, ensure, Context};
use serde::Deserialize;
use xshell::{cmd, Shell};

use crate::lint::{LintDiagnostic, LintRule, Severity, Tool};

const TOOL: Tool = Tool {
    probe: &["cargo-bylaw", "--version"],
    version: None,
    install: &["cargo", "install", "cargo-bylaw"],
};

#[derive(Deserialize)]
struct Output {
    version: u32,
    report: Option<Report>,
    error: Option<ErrorDetail>,
}

#[derive(Deserialize)]
struct ErrorDetail {
    kind: String,
    message: String,
}

#[derive(Deserialize)]
struct Report {
    rule_results: Vec<RuleResult>,
}

#[derive(Deserialize)]
struct RuleResult {
    rule_id: String,
    because: Option<String>,
    violations: Vec<Violation>,
}

#[derive(Deserialize)]
struct Violation {
    rule_id: String,
    severity: String,
    message: String,
    #[serde(default)]
    evidence: Vec<Evidence>,
}

#[derive(Deserialize)]
struct Evidence {
    description: String,
    span: Option<Span>,
}

#[derive(Deserialize)]
struct Span {
    path: String,
    start: Position,
    end: Position,
}

#[derive(Deserialize)]
struct Position {
    line: u32,
}

fn relative_path(root: &Path, path: &str) -> String {
    let candidate = Path::new(path);
    candidate
        .strip_prefix(root)
        .unwrap_or(candidate)
        .to_string_lossy()
        .into_owned()
}

fn severity(level: &str) -> Severity {
    if level == "warning" {
        Severity::Warning
    } else {
        Severity::Error
    }
}

pub struct Bylaw;

impl LintRule for Bylaw {
    fn name(&self) -> &'static str {
        "bylaw"
    }

    fn tools(&self) -> &'static [Tool] {
        &[TOOL]
    }

    fn run(&self, root: &Path) -> anyhow::Result<Vec<LintDiagnostic>> {
        let sh = Shell::new()?;
        sh.change_dir(root);
        let output = cmd!(sh, "cargo-bylaw check --format json")
            .ignore_status()
            .output()?;
        if output.stdout.is_empty() {
            ensure!(
                output.status.success(),
                "cargo-bylaw failed: {}",
                String::from_utf8_lossy(&output.stderr)
            );
            return Ok(Vec::new());
        }
        let parsed: Output =
            serde_json::from_slice(&output.stdout).context("invalid cargo-bylaw JSON output")?;
        ensure!(
            parsed.version == 1,
            "unsupported cargo-bylaw JSON schema: {}",
            parsed.version
        );
        if let Some(error) = parsed.error {
            bail!("cargo-bylaw {} error: {}", error.kind, error.message);
        }
        let Some(report) = parsed.report else {
            bail!("cargo-bylaw JSON output missing report");
        };
        let mut diagnostics = Vec::new();
        for rule in report.rule_results {
            let suffix = rule
                .because
                .as_deref()
                .map(|reason| format!(" ({reason})"))
                .unwrap_or_default();
            for violation in rule.violations {
                let rule_id = if violation.rule_id.is_empty() {
                    &rule.rule_id
                } else {
                    &violation.rule_id
                };
                let sev = severity(&violation.severity);
                let spans: Vec<_> = violation
                    .evidence
                    .iter()
                    .filter_map(|item| item.span.as_ref().map(|span| (item, span)))
                    .collect();
                if spans.is_empty() {
                    diagnostics.push(LintDiagnostic {
                        severity: sev,
                        file: String::new(),
                        line: 0,
                        end_line: 0,
                        message: format!("[{rule_id}] {}{suffix}", violation.message),
                    });
                } else {
                    for (item, span) in spans {
                        diagnostics.push(LintDiagnostic {
                            severity: sev,
                            file: relative_path(root, &span.path),
                            line: span.start.line,
                            end_line: span.end.line.max(span.start.line),
                            message: format!(
                                "[{rule_id}] {}: `{}`{suffix}",
                                violation.message, item.description
                            ),
                        });
                    }
                }
            }
        }
        ensure!(
            output.status.success() || !diagnostics.is_empty(),
            "cargo-bylaw failed: {}",
            String::from_utf8_lossy(&output.stderr)
        );
        Ok(diagnostics)
    }
}
