import Graphlog.Kernel
import Graphlog.Classes
import Graphlog.Merge
import Graphlog.Observe
import Graphlog.Contract
import Graphlog.Rules
import Graphlog.Synthesis

/-!
# Graphlog implementation contract

Run `lake build` here for the definitions, proofs, import boundaries and axiom audit.
Run `lake env lean --run Traces.lean` to check `isel-rules.json` and `index.html`.
Append `--update` to regenerate the rules, embedded sources and executions.

* Follow `Kernel.prepare` from polymorphic declarations to checked ground rules.
  `Kernel.published_clause` relates any complete partition of dirty work to source matches.
* `Frontier.closed_least` covers growing positive queries. See `Patterns.query_positive`
  for dynamic activation and congruence rebuilding in the TIR example.
* Start with `Program`, `Database`, `Fixpoint.Transfer` and `Fixpoint.schedule_independent`.
* Compare `step_membership` with `Plan.simulate` for final and round-visible observations.
* Read `saturate_least`, `Problem.check_iff` and `extract_optimal` for the solver boundary.
* `Behavior` is generic. TIR projects declaration bodies into `Reflection.Term` for both
  interpretation and the offline join. See `synthesize_sound` for runtime applicability.
* The TIR client is separate. Follow `Tir.Optimize.compile` to `install` and `installed_use`.
  Its fixture uses one i32 data port, one pointer and one state token.

The reference defines observable behavior, including errors. Its lists, ground
rule enumeration and exhaustive witness search are replaceable algorithms.
-/
