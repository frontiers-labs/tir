//! Cargo `build.rs` API for compiling Graphlog packages.
//!
//! Mirrors CDSL's `build_script.rs` batch API: resolves workspace packages via
//! `cargo metadata`, emits `cargo:rerun-if-changed`, type-checks the package once,
//! and writes each requested `OpDef` or `Program` output into `OUT_DIR`.

use std::{
    collections::{BTreeMap, btree_map::Entry},
    env, fs, io,
    path::{Path, PathBuf},
};

use crate::{CheckedProgram, Error, check, compiler_sources, elaborate, emit_rust};

/// A generated file requested by a Cargo build script.
pub enum OutputKind<'a> {
    /// Rust definitions emitted via `Emit<Rust>` for the selected module's exports.
    OpDef(&'a str),
    /// Compiled `GLOG` v1 pass bitcode and Rust wrapper module for the selected pass.
    Program(&'a str),
    /// Unified Rust output (all `Emit<Rust>` exports of the selected module).
    Rust(&'a str),
}

struct OutputFile<'a> {
    destination: &'a str,
    bytes: Vec<u8>,
}

/// Preserved CDSL-style `build.rs` batch compilation API supporting module globs (`pkg::mod::*`).
pub fn compile<'a>(
    outputs: impl IntoIterator<Item = (&'a str, OutputKind<'a>)>,
) -> Result<(), Error> {
    compile_with_packages(&[], outputs)
}

/// Batch compilation API with explicit external package root overrides
/// (`(package_name, path_to_defs_lib_glog)`) for non-workspace downstream crates.
pub fn compile_with_packages<'a>(
    packages: &[(String, PathBuf)],
    outputs: impl IntoIterator<Item = (&'a str, OutputKind<'a>)>,
) -> Result<(), Error> {
    let outputs = outputs.into_iter().collect::<Vec<_>>();
    if outputs.is_empty() {
        return Ok(());
    }

    let manifest = PathBuf::from(
        env::var_os("CARGO_MANIFEST_DIR")
            .ok_or_else(|| Error("missing CARGO_MANIFEST_DIR".into()))?,
    );
    let package =
        env::var("CARGO_PKG_NAME").map_err(|error| Error(format!("CARGO_PKG_NAME: {error}")))?;
    let out_dir = env::var_os("OUT_DIR").map(PathBuf::from);
    let defs = manifest.join("defs");
    if defs.is_dir() {
        println!("cargo:rerun-if-changed={}", defs.display());
    }
    let root = defs.join("lib.glog");

    let mut local_checked: Option<CheckedProgram> = None;
    let mut files = Vec::new();

    for (filter, kind) in outputs {
        let invalid_filter = || {
            Error(format!(
                "invalid filter {filter:?}; expected a module glob in `{package}` or {}",
                manifest.display()
            ))
        };
        let mut segments = filter
            .strip_suffix("::*")
            .ok_or_else(invalid_filter)?
            .split("::");
        let prefix = segments.next().ok_or_else(invalid_filter)?;
        let module: Vec<String> = segments.map(str::to_owned).collect();
        let pkg_norm = package.replace('-', "_");
        let dir_norm = manifest
            .file_name()
            .and_then(|s| s.to_str())
            .map(|s| s.replace('-', "_"));
        let local = prefix == package
            || prefix.replace('-', "_") == pkg_norm
            || dir_norm.as_deref() == Some(prefix.replace('-', "_").as_str());
        if !local
            || module.iter().any(|name| {
                name.is_empty()
                    || name.contains(['*', '/', '\\'])
                    || matches!(name.as_str(), "." | "..")
            })
        {
            return Err(invalid_filter());
        }

        let module_prefix = module.join("::");
        let prefix_opt = if module_prefix.is_empty() {
            None
        } else {
            Some(module_prefix.as_str())
        };

        if local_checked.is_none() {
            local_checked = Some(check_package_with(&root, packages)?);
        }
        let checked = local_checked.as_ref().unwrap();

        let (destination, bytes) = match kind {
            OutputKind::OpDef(dest) | OutputKind::Rust(dest) => {
                let rust = emit_rust::emit_opdefs_rs(checked, prefix_opt)?;
                (dest, rust.into_bytes())
            }
            OutputKind::Program(dest) => {
                let dest_path = resolve_dest(dest, out_dir.as_deref())?;
                let dest_dir = dest_path
                    .parent()
                    .filter(|p| !p.as_os_str().is_empty())
                    .ok_or_else(|| Error(format!("invalid Rust output {}", dest_path.display())))?;
                fs::create_dir_all(dest_dir).map_err(|error| path_error(dest_dir, error))?;
                let stem = dest_path
                    .file_stem()
                    .and_then(|s| s.to_str())
                    .ok_or_else(|| Error(format!("invalid Rust output {}", dest_path.display())))?;
                let entry_fn = emit_rust::find_pass_entry(checked, prefix_opt)?;
                let rust = emit_rust::emit_pass_bitcode(checked, &entry_fn, dest_dir, stem)?;
                (dest, rust.into_bytes())
            }
        };
        files.push(OutputFile { destination, bytes });
    }

    let mut pending = Vec::new();
    for OutputFile { destination, bytes } in files {
        let path = resolve_dest(destination, out_dir.as_deref())?;
        let parent = path
            .parent()
            .ok_or_else(|| Error(format!("invalid Rust output {}", path.display())))?;
        fs::create_dir_all(parent).map_err(|error| path_error(parent, error))?;
        pending.push((path, bytes));
    }
    let mut destinations = BTreeMap::new();
    for (path, bytes) in pending {
        let destination = canonical_destination(&path)?;
        match destinations.entry(destination) {
            Entry::Vacant(entry) => {
                entry.insert(bytes);
            }
            Entry::Occupied(entry) => {
                return Err(Error(format!(
                    "duplicate Rust output {} resolves to {}",
                    path.display(),
                    entry.key().display()
                )));
            }
        }
    }
    for (path, bytes) in destinations {
        fs::write(&path, bytes).map_err(|error| path_error(&path, error))?;
    }
    Ok(())
}

/// Resolves a workspace package name (or directory name) to its `defs/lib.glog` path.
pub fn resolve_workspace_package(name: &str) -> Result<PathBuf, Error> {
    compiler_sources::CargoMetadata::read(None)?.workspace_defs(name, true)
}

fn check_package_with(
    root: &Path,
    packages: &[(String, PathBuf)],
) -> Result<CheckedProgram, Error> {
    let (interner, decls, inputs) = elaborate::elaborate_file_with_packages(root, packages)?;
    for input in inputs {
        println!("cargo:rerun-if-changed={}", input.display());
    }
    let signature = check::check_program(interner, decls)?;
    Ok(CheckedProgram { signature })
}

fn resolve_dest(destination: &str, out_dir: Option<&Path>) -> Result<PathBuf, Error> {
    let path = Path::new(destination);
    if path.is_absolute() {
        Ok(path.to_path_buf())
    } else {
        Ok(out_dir
            .ok_or_else(|| Error("missing OUT_DIR".into()))?
            .join(path))
    }
}

fn canonical_destination(path: &Path) -> Result<PathBuf, Error> {
    match fs::symlink_metadata(path) {
        Ok(_) => {
            let file = fs::canonicalize(path).map_err(|error| path_error(path, error))?;
            if !file.is_file() {
                return Err(Error(format!(
                    "Rust output {} is not a file",
                    path.display()
                )));
            }
            Ok(file)
        }
        Err(error) if error.kind() == io::ErrorKind::NotFound => {
            let (Some(parent), Some(name)) = (path.parent(), path.file_name()) else {
                return Err(Error(format!("invalid Rust output {}", path.display())));
            };
            let parent = fs::canonicalize(parent).map_err(|error| path_error(parent, error))?;
            Ok(parent.join(name))
        }
        Err(error) => Err(path_error(path, error)),
    }
}

fn path_error(path: &Path, error: io::Error) -> Error {
    Error(format!("{}: {error}", path.display()))
}
