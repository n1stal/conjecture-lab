# A zigzag counterexample to Clemen–Dumitrescu–Liu Problem 5.2

For every n ≥ 6, take the n integer lattice points (i, i mod 2), i = 0, …, n−1. They give exactly n−1 distances with multiplicities n−1, …, 1. They nevertheless lie on neither a line nor a circle plus one exceptional point.

- **Source:** Felix Christian Clemen, Adrian Dumitrescu, and Dingyuan Liu, [On multiplicities of interpoint distances](https://arxiv.org/html/2505.04283v5#S5), *Acta Mathematica Academiae Scientiarum Hungaricae* 177 (2025), 231–245, Problem 5.2, **first question**. [DOI](https://doi.org/10.1007/s10474-025-01562-y).
- **Scope:** This refutes the stronger three-family classification in Problem 5.2, not merely the original Erdős #958 (already refuted by the paper's Observation 5.1 and formally verified in [PALOMAR-2026-10-05-000004](https://palomar-registry.org/entry.html?id=PALOMAR-2026-10-05-000004&version=1)). The authors also settled Problem 5.2's second question in Proposition 5.3. The present uniform counterexample concerns their first question.
- **Proof:** [PROOF.md](PROOF.md)
- **Lean:** `CDLZigzag.source_problem_5_2_false` refutes eventual classification by all three explicit equal-step families. `CDLZigzag.all_n_counterexample` establishes the exact multiplicity profile and stronger arbitrary line/circle-plus-one exclusion at every n ≥ 6.
- **Checks:** Lean 4.36.0, pinned Mathlib, strict compilation and matching Challenge/Solution declaration ASTs. See [verification.md](verification.md).
- **Authorship:** Jaime Nistal directed and sponsored this work; OpenAI Codex AI agents developed and checked the mathematical proof. No author endorsement or human peer review is claimed.

Reproduce: `lake exe cache get && lake build Solution`.
