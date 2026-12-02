# Finite-field chain characteristic evaluation

A complete solution to Lazzaro–Wakefield–Weiss Problem 4.3: the diagonal chain characteristic evaluation counts tuples with an even terminal run in each represented hyperplane.

See [PROOF.md](PROOF.md) for the mathematical proof and [SOURCE_AUDIT.md](SOURCE_AUDIT.md) for scope and prior-art checks. The selected Lean theorem is in Solution.lean. The standalone Challenge.lean contains only the intended theorem placeholder. All support modules and Solution are strict-kernel checked with Lean 4.36.0.

Reproduce with `lake exe cache get` and `lake build Solution`.

Jaime Nistal directed the research; OpenAI AI agents derived and formalized the proof. Source authors have not been contacted. This package is not a claim of external peer review.
