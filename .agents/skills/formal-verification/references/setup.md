# Tool setup

Install the versions used by the formal test job. The Hax CLI downloads
Charon and Aeneas from the pins in the workspace `hax.toml`.

```sh
cargo install --locked cargo-hax --version 0.5.0
cargo hax tools install
rustup toolchain install nightly-2026-09-17 --profile minimal --component rustc-dev,rust-src,llvm-tools
opam install rocq-runtime.9.2.0 rocq-core.9.2.0 rocq-stdlib.9.2.0
opam exec -- cargo xtask formal-test
```

Verify `cargo hax --version`, `cargo hax tools show`, and `rocq --version`
before diagnosing extraction. Charon and Kani may require a different Rust
nightly from the workspace.

## Kani

The existing harnesses were checked with Kani 0.68.0. Install the verifier package
and run its separate setup step when missing:

```sh
cargo install --locked kani-verifier --version 0.68.0
cargo kani setup
cargo kani --version
```

The [Kani installation guide](https://model-checking.github.io/kani/install-guide.html)
documents both steps and supported host platforms. `cargo kani setup` downloads
the compiler, solver, and supporting toolchain. A present cargo plugin is not
evidence that setup has completed. If version invocation reports missing setup,
run setup before attempting proofs.

Use the repository's current version requirements if they change. Recheck any
recorded intrinsic limitations when upgrading; a successful installation alone
does not establish that a previously unsupported proof now works.
