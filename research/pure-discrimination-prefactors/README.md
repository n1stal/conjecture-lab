# Pure-state discrimination: exact phase-general prefactors and broader classification

Private source-and-paper package, 2026-12-04. No registry filing or
external outreach is represented.

## Actual strict theorem (whole all-phase uniform equi-overlap family)

Let \(m\ge2\) normalized complex pure states have uniform prior and
common offdiagonal overlap modulus \(0<r<1\). There is no restriction
on the overlap phases, Gram rank, or finite ambient dimension. Let
\(L_N\) be the optimized individual adaptive error of \(N\) fresh
copies (arbitrary finite PSD complete quantum POVM at each classical
history), and \(E_N\) the full collective minimum error on the actual
tensor-product state space. The two exact Lean endpoints are:

- `PurePrefactor.pure_equi_matrix_actual_all_lower`: for every
  \(r\in(0,1)\), \(E_N/r^{2N}\to(m-1)/4\) and the local normalized
  errors eventually exceed every number below \((m-1)^2/4\).
  This is a universal lower, permitting divergence.
- `PurePrefactor.pure_equi_matrix_actual_full`: if also
  \(r\le1/(m-1)\), then \(L_N/r^{2N}\to(m-1)^2/4\) and
  \(L_N/E_N\to m-1\), exactly.

These endpoints reuse the exact raw physical matrix definitions and
two-way weighted-span isometry / complementary zero-mass effect
bridge of the foundational negative-family theorem, which remains
included. The new one-step phase transport preserves every prior
and actual Gram, and the collective upper uses a genuine positive
Gram square root with explicit all-phase spectral remainder.
No proxy or restricted real-amplitude model is assumed.

## Broader mathematical work, separately labeled

The paper's complete all-prior, all-component maximal-overlap
ratio-one characterization via finite semialgebraic sign-state
viability is mathematically written and independently adversarially
reviewed. It is **not** kernel checked in full. The arbitrary-prior
allocation potential \(J\) lower and upper companion is also
mathematical only, not an extra Lean claim. `specification/`
contains target propositions only, excluded from replay.

The original 2005 Vienna OQP31 universal ratio-one proposal has a
prior November 2026 trine disproof by Yuxuan Zhang. Binary equality
is prior Acín et al. (2005). Related Fields et al. ITW 2024
(DOI 10.1109/ITW61385.2024.10807030) investigates binary projective
measurements and sequential stopping rather than these exact
fixed-horizon arbitrary-POVM prefactors. We explicitly credit
prior work. No first-disproof or exhaustive priority claim is made.

## Strict isolated replay

All 24 listed source modules passed a separate clean, source-only
Lean 4.36.0 replay with warning-as-error and standard three axioms
only (`propext`, `Classical.choice`, `Quot.sound`); each source and
each .olean matched the staged run byte for byte.

Exact final source SHA-256 (both endpoints):
`f4fc14aec6947f92e2779c81c81b98fd29b15a39201e8b5b59d7164bd1dcaabf`.
Exact fresh replay log:
`6ad5735ae484ae96afa9ebcd383b1ed7ec3adcd45a669f31dde357176cc2f4e7`.
The primary literal semantic audit passed the same endpoint hash and
the mathematical phase-independent Gram/terminal/phase-transport
proof (independent APPT agent). This is not external peer review.

For a fresh portable replay with Lean/Lake installed, use pinned
toolchain/manifest (Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842),
`lake exe cache get`, then `./replay-portable.sh`.
`MODULES.txt` gives complete dependency order. `FRESH-REPLAY.log`,
`OBJECT-SHA256.txt`, and `FRESH-SOURCE-SHA256.txt` preserve the
exact isolated receipts. `SOURCE-SHA256.txt` checks packaged source.
The .olean files themselves are not included.

`paper.pdf` / `paper.tex` give the unified full mathematical
manuscript with precise verification distinction. The markdown notes
preserve the larger research history and independent audits.
Research directed by Jaime Nistal, with substantial OpenAI Codex
assistance. No external referee endorsement is asserted.

