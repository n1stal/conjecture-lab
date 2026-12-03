# Lean evidence for the monotone-weighted Frankl reduction

This independent research-notebook package proves an equivalence of abundance bounds, not the full union-closed sets conjecture. See [the notebook](../frankl-union-closed.md).

- Lean: `leanprover/lean4:v4.36.0`
- Mathlib commit: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- Main theorem: `FranklWeighted.monotone_iff_uniform`

In an existing Mathlib project pinned to the above revision, run `lake env sh /path/to/replay-weighted.sh` (replace the path with the actual script path). Alternatively, set `LEAN` and `LEAN_PATH` for that pinned toolchain and run the script directly. It compiles the four modules in order to a fresh temporary directory with warnings treated as errors, and prints kernel axiom dependencies. The selected theorem uses only `propext`, `Classical.choice`, `Quot.sound`. On 3 December 2026 all four were independently replayed by a separate run. This is local mechanical evidence, not a peer-reviewed or registered result.

`sha256sum -c SHA256SUMS` verifies the included sources and replay script.
