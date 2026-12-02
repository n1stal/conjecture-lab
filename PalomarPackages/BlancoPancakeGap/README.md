# Blanco's generalized pancake spectral-gap conjecture

**Jaime Nistal**, with OpenAI Codex.

Source: Saúl A. Blanco, *On the Laplacian spectral gap of generalized pancake
graphs*, [arXiv:2608.15398v2](https://arxiv.org/abs/2608.15398v2), Conjecture 5.1.

For every pair of integers m,n ≥ 2, the Laplacian spectral gaps of the
full colored pancake graph and its distinguished color-position Schreier graph
coincide if and only if

```
m <= 5 OR (m = 6 AND n >= 7).
```

This is the complete if-and-only-if statement in the source, using both
unnormalized Laplacians. Both graphs have the same normalization factor, so the
classification is also the one for their normalized Laplacians.

- [Complete mathematical proof](PROOF.md)
- [Precise correspondence with the original graph definitions](SOURCE_MODEL.md)
- [Prior-art and novelty check](PRIOR_ART.md)
- [Scalar inequalities and exact certificates](SCALAR_PROOF.md)
- [Signed finite cases](SIGNED_FINITE_BASE.md)
- [Pentary finite word certificates](FINITE_M5_CERTIFICATES.md)

## Formalization

The selected theorem is `Pancake.blanco_conjecture_5_1` in
[`Solution.lean`](Solution.lean). The independent
[`Challenge.lean`](Challenge.lean) states the same theorem and actual graph
models independently, with **only Mathlib imports**. It contains the elementary
prefix/deck model inline, not an import of a sibling source. The same model
is defined on the Solution side in [`PancakePrefix.lean`](PancakePrefix.lean).
Version 3 expresses the well-definedness and involutivity proof fields
using explicit public theorem terms, ensuring identical generated constants
across independently named modules. The value of the prefix reversal,
generator action, and theorem statement are unchanged. The Challenge’s
one deliberate placeholder is never imported by the solution.

The project pins Lean 4.36.0 and Mathlib commit
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

```sh
lake update
lake exe cache get
lake build Solution
python3 verify.py
```

The last command builds the entire local dependency closure in fresh, separate Challenge and Solution output directories,
allowing no proof placeholder in the solution, compares the raw elaborated model
definitions and target statement from the independently built Challenge and
Solution, and prints the exact selected theorem's axiom list. The only allowed
axioms are `propext`, `Classical.choice`, and `Quot.sound`.

Some older proof modules explicitly turn off a few style-only linters (e.g.
unused simp arguments or redundant tactic combinators). Every solution module
is still built with warnings treated as errors for active diagnostics and with
the same kernel checks; no proof obligation or logical axiom is suppressed.
The source provenance manifest records these nonmathematical changes. Numeric
search tools in [tools/](tools/) are optional and untrusted: all finite
certificates used by the theorem are checked directly by the Lean kernel.

This is a formal verification and mathematical write-up, not a statement of
human peer review. Prior contributions, notably the strict ((m,n)=(6,2))
counterexample credited by Blanco to Qiyuan (Alex) Gu, are not new results of
this project.
