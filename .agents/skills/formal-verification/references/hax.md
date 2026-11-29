# Extract a production Rust proof target

Add a scenario under `proofs/<name>/rocq/` in its Cargo package. List the
production entry points, one Charon argument per line, in `charon.args`.

```text
--start-from=my_crate::module::lookup
```

Use the Rust crate and item paths, which may differ from Cargo package names.
Select each target whose correctness is claimed. An opaque dependency may have
an explicit model. The target must retain its extracted body.

List the Rocq sources in dependency order in `_CoqProject`. The runner emits
`Primitives.v`, `Extraction_Types.v`, and `Extraction_Funs.v` into scratch.
Maintain the required `Extraction_*External.v` definitions and the theorem
files in the scenario. External contracts must state the actual assumptions
the theorem uses.

Prove loop termination with a bound on translation fuel where proving total
correctness. A statement conditional on successful execution does not establish
termination by itself. Check exported theorem dependencies with
`Print Assumptions`, and test a meaningful mutation of the selected Rust
implementation. Run `cargo xtask formal-test -p <package>` after restoring it.
