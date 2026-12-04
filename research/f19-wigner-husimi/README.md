# Wigner–Husimi multimode sharp-extension disproof

Jaime Nistal (Conjecture Lab; AI-assisted research by OpenAI Codex).
Source question: Christos N. Gagatsos, arXiv:2611.30969v1,
Conjecture 1 and Section VII(iii).

## Verified theorem and scope

The 21 Lean modules of the accompanying source package prove the actual
physical pure-state counterexample in every integer number of modes m≥3:
there exists a measurable complex wavefunction on ℝ^m of squared L²
norm one, with finite physical Wigner and Husimi observations, for which
the proposed sharp constant (8π)^(-m) fails.

The final declarations are F19.sharp_multimode_counterexample and
F19.sharp_multimode_false in lean/Normalization.lean. The construction
uses twelve chirped Gaussian packets at squeeze 100, with sufficiently
large finite separation given by proved L¹ continuity and localization.
The Lean proof explicitly computes the physical Gaussian transforms; it
does not assume any Gaussian-envelope proxy. The actual fixed numerical
separation 10^40 and Schwartz-space regularity are proved in the paper,
but not separately asserted as verified formal theorems.

The mathematical paper also proves an optimal all-dimension bilinear
cross-Wigner–Husimi bound, a stronger pure/mixed uniform weak bound, and
the exact exponential dimensional growth of the sharp-normalized
auto-Wigner supremum. Those accompanying theorems are mathematically
proved and independently internally audited, **not yet Lean-verified**.
The companion separated-Gaussian mechanism characterization has the
same mathematical-only status. The sharp single-mode conjecture and
sharp two-mode extension remain unresolved.

## Replay

The source uses Lean 4.36.0 (commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9)
and Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
The ordered source modules are listed in lean/MODULES.txt.
For a Linux execution environment with the pinned dependencies already
built, set LEAN to the pinned Lean executable and MATHLIB_LEAN_PATH to
the colon-separated dependency-only Lean build directories.
Run: cd lean && ./verify.sh
The script starts with an empty output directory and no existing project
.olean files, runs serially with strict warnings-as-errors, and includes
a conservative memory guard. The receipt is fresh-replay-20261204.log.
The two final declarations depend only on the standard Lean axioms
propext, Classical.choice, and Quot.sound. No admitted proof steps
or project object files are included.

## Reading

- paper/paper.pdf: mathematical paper, including the exact
  formal-verification boundary.
- paper/paper.tex: corresponding typesetting source.
- SEPARATED-GAUSSIAN-MECHANISM.md: independently audited restricted
  Gaussian-mechanism classification, mathematical only.
- INDEPENDENT-SEMANTIC-AUDIT-20261204.md: independent audit of the
  exact physical Lean statement and constructions.
- verify_scalar.py and verify-scalar.log: reproducible rational
  certificate for the explicit mathematical witness, distinct from
  the Lean finite-existence proof.

## Credit

The prior outer interference formula is credited to Van Herstraeten and
Cerf (Phys. Rev. A 112, 062207 (2025), arXiv:2411.05562v2); the generalized
Wehrl inequality is credited to Lieb and Solovej (Acta Math. 212,
379–398 (2014), arXiv:1208.3632v1). The paper reproduces the exact
source question and normalization. A bounded prior-art search did not
locate this particular cross coefficient or multimode disproof;
no comprehensive priority claim or independent public peer review is
asserted.
