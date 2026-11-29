use std::{
    collections::BTreeSet,
    env, fs,
    path::{Component, Path, PathBuf},
};

use anyhow::{ensure, Context, Result};
use clap::Args;
use serde::Deserialize;
use xshell::{cmd, Shell};

#[derive(Args)]
pub struct Options {
    /// Limit formal proofs to this Cargo workspace package.
    #[arg(short, long)]
    pub package: Option<String>,
}

#[derive(Deserialize)]
struct Metadata {
    packages: Vec<Package>,
    workspace_members: Vec<String>,
    target_directory: PathBuf,
}

#[derive(Deserialize)]
struct Package {
    id: String,
    name: String,
    manifest_path: PathBuf,
    #[serde(default)]
    metadata: serde_json::Value,
}

#[derive(Deserialize)]
struct HaxConfig {
    tools: ToolPins,
}

#[derive(Deserialize)]
struct ToolPins {
    charon: String,
    aeneas: String,
}

#[derive(Deserialize)]
struct CharonToolchain {
    toolchain: RustToolchain,
}

#[derive(Deserialize)]
struct RustToolchain {
    channel: String,
}

struct RocqTools {
    charon: PathBuf,
    aeneas: PathBuf,
    rust: String,
}

struct PackageProofs<'a> {
    package: &'a Package,
    rocq: Vec<PathBuf>,
    kani: bool,
}

#[derive(Deserialize)]
struct KaniReport {
    verification_results: KaniResults,
}

#[derive(Deserialize)]
struct KaniResults {
    results: Vec<KaniHarness>,
}

#[derive(Deserialize)]
struct KaniHarness {
    harness_id: String,
    checks: Vec<KaniCheck>,
}

#[derive(Deserialize)]
struct KaniCheck {
    category: String,
    status: String,
    description: String,
}

pub fn run(root: &Path, options: Options) -> Result<()> {
    let sh = Shell::new()?;
    sh.change_dir(root);
    let output = cmd!(sh, "cargo metadata --no-deps --format-version 1")
        .read()
        .context("failed to run cargo metadata")?;
    let metadata: Metadata = serde_json::from_str(&output)?;
    let mut proofs = Vec::new();
    for package in &metadata.packages {
        if !metadata.workspace_members.contains(&package.id)
            || options
                .package
                .as_ref()
                .is_some_and(|name| name != &package.name)
        {
            continue;
        }
        let directory = package
            .manifest_path
            .parent()
            .context("manifest has no parent")?;
        let rocq = rocq_scenarios(&directory.join("proofs"))?;
        let kani = package.metadata.get("kani").is_some();
        if !rocq.is_empty() || kani {
            proofs.push(PackageProofs {
                package,
                rocq,
                kani,
            });
        }
    }
    ensure!(
        !proofs.is_empty(),
        "no configured Rocq or Kani proofs for {}",
        options.package.as_deref().unwrap_or("the workspace")
    );

    let tools = proofs
        .iter()
        .any(|proof| !proof.rocq.is_empty())
        .then(|| RocqTools::load(&sh))
        .transpose()?;
    for proof in proofs {
        let package_name = &proof.package.name;
        if let Some(tools) = &tools {
            for scenario in proof.rocq {
                tools
                    .check(&sh, package_name, &scenario)
                    .with_context(|| format!("Rocq proof failed for {}", scenario.display()))?;
            }
        }
        if proof.kani {
            cmd!(sh, "cargo kani --version")
                .output()
                .context("formal-test requires Kani; install cargo-kani and put it in PATH")?;
            let report_directory = sh.create_dir(metadata.target_directory.join("formal-test"))?;
            let report_path = report_directory.join(format!("{package_name}.json"));
            sh.remove_path(&report_path)?;
            cmd!(
                sh,
                "cargo kani -p {package_name} -Z unstable-options --export-json {report_path}"
            )
            .run()
            .with_context(|| format!("Kani proofs failed for package `{package_name}`"))?;
            let report: KaniReport = serde_json::from_str(&sh.read_file(&report_path)?)
                .with_context(|| {
                    format!("failed to parse Kani report {}", report_path.display())
                })?;
            ensure!(
                !report.verification_results.results.is_empty(),
                "no Kani proof harnesses ran for package `{package_name}`; see {}",
                report_path.display()
            );
            for harness in report.verification_results.results {
                for check in harness.checks {
                    ensure!(
                        check.category != "cover" || check.status == "Satisfied",
                        "unreached Kani cover in `{}`: {} ({}); see {}",
                        harness.harness_id,
                        check.description,
                        check.status,
                        report_path.display()
                    );
                }
            }
        }
    }
    Ok(())
}

fn rocq_scenarios(directory: &Path) -> Result<Vec<PathBuf>> {
    let entries = match fs::read_dir(directory) {
        Ok(entries) => entries,
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => return Ok(Vec::new()),
        Err(error) => return Err(error.into()),
    };
    let mut scenarios = Vec::new();
    for entry in entries {
        let rocq = entry?.path().join("rocq");
        if rocq.is_dir() {
            scenarios.push(rocq);
        }
    }
    scenarios.sort_unstable();
    Ok(scenarios)
}

impl RocqTools {
    fn load(sh: &Shell) -> Result<Self> {
        let config: HaxConfig = toml::from_str(&sh.read_file("hax.toml")?)?;
        let cache = env::var_os("XDG_CACHE_HOME")
            .map(PathBuf::from)
            .filter(|path| path.is_absolute())
            .or_else(|| env::var_os("HOME").map(|home| PathBuf::from(home).join(".cache")))
            .context("cannot locate the Hax tool cache")?
            .join("hax/tools");
        cmd!(sh, "rocq --version")
            .run()
            .context("formal-test requires Rocq on PATH")?;
        cmd!(sh, "cargo hax tools install")
            .run()
            .context("install cargo-hax to resolve the pinned Charon and Aeneas tools")?;
        let charon = cache.join("charon").join(config.tools.charon);
        let toolchain: CharonToolchain =
            toml::from_str(&sh.read_file(charon.join("rust-toolchain"))?)?;
        Ok(Self {
            charon: charon.join("charon"),
            aeneas: cache
                .join("aeneas")
                .join(config.tools.aeneas)
                .join("aeneas"),
            rust: toolchain.toolchain.channel,
        })
    }

    fn check(&self, sh: &Shell, package: &str, scenario: &Path) -> Result<()> {
        let output = sh.create_temp_dir()?;
        let dir = output.path();
        let llbc = dir.join("Extraction.llbc");
        let args = sh.read_file(scenario.join("charon.args"))?;
        let args = args.lines().map(str::trim).filter(|arg| !arg.is_empty());
        let charon = &self.charon;
        cmd!(
            sh,
            "{charon} cargo --preset=aeneas --dest-file {llbc} {args...} -- -p {package} --lib"
        )
        .env("RUSTUP_TOOLCHAIN", &self.rust)
        .run()
        .context("Charon extraction failed")?;

        let aeneas = &self.aeneas;
        cmd!(
            sh,
            "{aeneas} -backend coq -split-files -loops-to-rec -use-fuel -dest {dir} {llbc}"
        )
        .run()
        .context("Aeneas Rocq emission failed")?;
        let _dir = sh.push_dir(dir);
        adapt_rocq_library(sh, scenario)?;

        let project = sh.read_file(scenario.join("_CoqProject"))?;
        let sources: Vec<_> = project
            .lines()
            .map(str::trim)
            .filter(|line| !line.is_empty())
            .collect();
        ensure!(
            sources.contains(&"Extraction_Funs.v")
                && sources
                    .iter()
                    .any(|source| scenario.join(source).is_file()
                        && !source.starts_with("Extraction_")),
            "_CoqProject must include the extracted functions and a maintained proof"
        );
        let allowances = scenario.join("assumptions.txt");
        let allowances = if allowances.is_file() {
            sh.read_file(allowances)?
        } else {
            String::new()
        };
        let allowed: BTreeSet<_> = allowances.lines().map(str::trim).collect();
        let mut audited = false;
        for source in sources {
            let path = Path::new(source);
            ensure!(
                matches!(path.components().next(), Some(Component::Normal(_)))
                    && path.components().count() == 1
                    && path.extension().is_some_and(|ext| ext == "v"),
                "expected a Rocq source filename in _CoqProject, found {source}"
            );
            let maintained = scenario.join(path);
            if maintained.is_file() {
                ensure!(
                    !dir.join(path).exists(),
                    "maintained input shadows generated file {source}"
                );
                sh.copy_file(maintained, path)?;
            }
            let report = cmd!(sh, "rocq compile {source}").read()?;
            audited |= check_assumptions(&report, source, &allowed)?;
        }
        ensure!(audited, "no Rocq assumption audits ran");
        Ok(())
    }
}

fn check_assumptions(report: &str, source: &str, allowed: &BTreeSet<&str>) -> Result<bool> {
    let mut audited = false;
    let mut in_axioms = false;
    let mut unexpected = BTreeSet::new();
    for line in report.lines() {
        match line {
            "Axioms:" => {
                audited = true;
                in_axioms = true;
                continue;
            }
            "Closed under the global context" => {
                audited = true;
                in_axioms = false;
                continue;
            }
            _ if !in_axioms || line.is_empty() || line.starts_with(char::is_whitespace) => {
                continue;
            }
            _ => {}
        }
        // Rocq reports unsafe assumptions such as disabled guard checking as
        // prose, without the colon used for axioms.
        let name = line.split_once(" :").map_or(line, |(name, _)| name);
        if !allowed.contains(name)
            && !matches!(
                name,
                "Primitives.Primitives.isize_min"
                    | "Primitives.Primitives.isize_max"
                    | "Primitives.Primitives.usize_max"
                    | "Primitives.Primitives.isize_min_bound"
                    | "Primitives.Primitives.isize_max_bound"
                    | "Primitives.Primitives.usize_max_bound"
            )
        {
            unexpected.insert(name);
        }
    }
    ensure!(
        unexpected.is_empty(),
        "{source} uses unexpected Rocq assumptions: {unexpected:?}"
    );
    Ok(audited)
}

fn adapt_rocq_library(sh: &Shell, scenario: &Path) -> Result<()> {
    let primitives = sh.read_file("Primitives.v")?;
    // The upstream unconditional constructor can produce a nonempty array of Empty_set.
    let mut primitives = primitives.replace(
        "Axiom mk_array : forall {T : Type} (n : usize) (l : list T), array T n.\n",
        "",
    );
    primitives = primitives.replace(
        "  core_clone_Clone_clone_from : self -> self -> result self\n}.\n",
        "  core_clone_Clone_clone_from : self -> self -> result self\n}.\n\nArguments core_clone_Clone_clone {self} _ _.\n",
    );
    // The second component is the state written back through the mutable borrow.
    primitives = primitives.replace(
        "Definition core_mem_replace {a : Type} (x : a) (y : a) : a * a := (x, x) .",
        "Definition core_mem_replace {a : Type} (x : a) (y : a) : a * a := (x, y) .",
    );
    for (fragment, start, end) in [
        (
            "SliceModels.v.inc",
            "Axiom slice_len :",
            "Axiom slice_update_usize :",
        ),
        (
            "RangeModels.v.inc",
            "Axiom core_slice_index_SliceIndexRangeUsizeSlice_get :",
            "(* [core::slice::index::[T]::index_mut]: forward function *)",
        ),
        (
            "VecModels.v.inc",
            "(* [core::slice::index::usize::get]: forward function *)",
            "End Primitives.",
        ),
    ] {
        let path = scenario.join(fragment);
        if path.is_file() {
            let start = primitives
                .find(start)
                .with_context(|| format!("Aeneas model start changed for {fragment}"))?;
            let end = primitives[start..]
                .find(end)
                .with_context(|| format!("Aeneas model end changed for {fragment}"))?;
            primitives.replace_range(start..start + end, &sh.read_file(path)?);
        }
    }
    sh.write_file("Primitives.v", primitives)?;

    // Rocq 9.2's prelude also defines result and Ok. Import nested Aeneas
    // modules after its generated Include statements so names resolve consistently.
    for (module, dependencies) in [
        (
            "Extraction_Types",
            &["Primitives", "Extraction_TypesExternal"][..],
        ),
        (
            "Extraction_Funs",
            &[
                "Primitives",
                "Extraction_TypesExternal",
                "Extraction_Types",
                "Extraction_FunsExternal",
            ][..],
        ),
    ] {
        let path = format!("{module}.v");
        let mut contents = sh.read_file(&path)?;
        let header = format!("Module {module}.\n");
        let imports: Vec<_> = dependencies
            .iter()
            .filter(|name| {
                **name == "Primitives"
                    || contents.contains(&format!("Require Import {name}."))
                    || (**name == "Extraction_TypesExternal"
                        && module == "Extraction_Funs"
                        && scenario.join("Extraction_TypesExternal.v").is_file())
            })
            .map(|name| format!("{name}.{name}"))
            .collect();
        ensure!(
            contents.contains(&header),
            "Aeneas output is missing {module}"
        );
        contents = contents.replacen(
            &header,
            &format!("{header}Import {}.\n", imports.join(" ")),
            1,
        );
        sh.write_file(path, contents)?;
    }
    Ok(())
}
