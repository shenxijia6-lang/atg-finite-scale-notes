# Lean proofs for the finite wire papers

[FiniteWire.lean](FiniteWire.lean) imports the project. The [correspondence tables](../proof-status.md) give the hypotheses and the specializations used in each paper.

## Reproduce the checks

Install Git, elan and Python 3.9 or later. Run the following from the repository root. The first run needs network access to download the pinned toolchain, packages and mathlib cache.

```sh
cd lean
lake exe cache get
python3 verify.py
```

The [toolchain](lean-toolchain) selects Lean 4.32.1. The [manifest](lake-manifest.json) pins mathlib to `520045ab14e26149ee970e2e617ca04b09bde5d6` and fixes the transitive package revisions. The cache command retrieves compiled dependencies. The project sources build locally.

[verify.py](verify.py) runs the following commands. To inspect the printed types and axiom lists directly, run these commands from this directory.

```sh
lake build
lake env lean -DwarningAsError=true Check.lean
lake env leanchecker --fresh -v FiniteWire
```

The script also checks that [Check.lean](Check.lean) produces one ordered axiom report per selected declaration and rejects any axiom outside `propext`, `Classical.choice` and `Quot.sound`. The list covers 141 declarations from the underlying development and three proofs in [CheckRoute.lean](CheckRoute.lean). Fresh replay checks the full import closure of `FiniteWire` in an empty kernel environment. It can take several minutes. To reduce concurrency on a machine with limited memory, set `LEAN_NUM_THREADS=2` before running the commands.

## Where to read the proofs

| Paper and result | Lean declarations | Source |
| --- | --- | --- |
| Main, Theorem 1.1 | `wire_limits`, `wire_power_finite`, `word_coefficients` | [WireOutcomes](ATG/WireOutcomes.lean), [WordLimits](ATG/WordLimits.lean) |
| Main, Theorem 1.2 | `wire_crossing`, `wire_power_Q` | [WireOutcomes](ATG/WireOutcomes.lean) |
| Main, slice proof and path criterion | `log_excess`, `bridge_from_slices`, `path_from_slices` | [CheckRoute](CheckRoute.lean) |
| Main, Corollary 3.3 | `path_wire` | [RawPath](FiniteSupplement/RawPath.lean) |
| Supplement, rigidity and converses | `collinear_rigidity`, `collinear_converse`, `near_rigidity`, `near_converse` | [Partitions](FiniteSupplement/Partitions.lean), [Near](FiniteSupplement/Near.lean) |
| Supplement, four labels | `four_points_by_length`, `endpoint_open`, `endpoint_tie` | [Placement](FiniteSupplement/Placement.lean), [EndpointPrice](FiniteSupplement/EndpointPrice.lean) |
| Supplement, half-unit error | `half_explicit_optimum`, `half_minimum`, `half_value` | [HalfWitness](FiniteSupplement/HalfWitness.lean), [HalfCost](FiniteSupplement/HalfCost.lean) |

[WireResults.lean](WireResults.lean) imports nine modules whose transitive imports cover the selected results. The 177 original modules include supporting definitions, intermediate results and some conditional comparisons. A module can be imported even when a particular theorem uses none of its hypotheses. The selected declarations have a narrower proof dependency graph.

A successful run verifies the formal statements under their stated hypotheses. Checking the translation between the papers and Lean still requires mathematical review.
