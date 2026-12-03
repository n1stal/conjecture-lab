# The sharp Schmidt-two white-noise bound

The entire Schmidt-number-two case of Lieven Clarisse's 2005/2006
Conjecture II.1 holds: on every finite-dimensional complex bipartite
system, any trace-one positive matrix rho satisfies
SN(I + beta rho) <= 2 for -1 <= beta <= 14. The endpoint 14 is sharp.
A partial-transpose eigenvalue strictly below -1/14 guarantees
one-copy distillability. At equality, the explicit four-level
Werner state supplies a counterexample for one-copy distillability.

[Paper (PDF)](paper/paper.pdf) · [TeX source](paper/paper.tex) ·
[Audited mathematical proof manuscript (original proof draft)](PROOF-MATHEMATICAL.md)

## Exact scope

This proves the universal k=2 case of Clarisse, "Schmidt balls around
the identity" (final journal title "On the Schmidt robustness of
pure states"), J. Phys. A 39 (2006), 4239–4249, Conjecture II.1
([arXiv:quant-ph/0512012](https://arxiv.org/abs/quant-ph/0512012);
[DOI](https://doi.org/10.1088/0305-4470/39/16/010)). The result
quantifies over all finite bipartite dimensions and all density
operators, not a dimension-limited or pure-state-only case.
The positive k=1 ray endpoint is due to Vidal and Tarrach; the negative
interval follows from the Gurvits–Barnum separable-ball theorem.
We do not resolve the original conjecture for k>=3, the distinct
filtered-witness conjecture II.2, or multiple-copy distillability.
The same theorem also proves both χ=2 criteria of the later
[Abellanet-Vidal et al., Conjecture 1](https://arxiv.org/html/2604.02420v4#S5.SS1),
Quantum 10, 2260 (2026), in which the authors explicitly report
unsuccessful proof/counterexample attempts. Their general χ≥3 claim
is not resolved. See [primary-source audit](PRIOR-ART.md).

The literal physical definitions are all in Statement.lean:
rankK k z expresses z as a sum of k actual product tensor
vectors, allowing zero summands, and schmidtK k X expresses X as a
finite nonnegative combination of those true pure projectors.
The theorem uses actual Mathlib complex matrices, PosSemidef,
trace and partial transpose; there is no surrogate predicate,
assumed Schmidt decomposition, or hypothesis on the spectrum.
The proof obtains Schmidt coefficients by the genuine spectral
decomposition of the rectangular amplitude Gram matrix.

The selected exact endpoints are:
- ClarisseK2.clarisse_schmidt_two_white_noise: the complete interval;
- ClarisseK2.clarisse_sharpness: one genuine density matrix refuting
  the claim for every beta>14;
- ClarisseK2.one_copy_distillability_strict: an actual normalized
  partial-transpose eigenvector with eigenvalue <-1/14 implies an
  actual rank-at-most-two negative quadratic form;
- ClarisseK2.one_copy_equality_counterexample: an actual normalized
  Werner state has an eigenvector at -1/14 and is nonnegative on
  every rank-at-most-two vector;
- ClarisseK2.absolute_SN2_of_spectral_threshold: the exact arbitrary
  threshold sufficient condition, with all actual global unitaries;
- ClarisseK2.abms_conjecture_one_chi_two: both exact spectral inequalities
  of Abellanet-Vidal et al. (Quantum 10, 2260, 2026), Conjecture 1,
  at χ=2, in arbitrary finite bipartite dimensions;
- ClarisseK2.clarisse_sharpness_each_dim: the coefficient 14 is
  optimal in every system with both local dimensions at least four.

## Proof structure

The 21 Clarisse-specific modules form a finite constructive proof.
The scalar-budget lemmas choose the radius; matrix-Gram and
rank-reduction modules produce an exact finite real correlation
ensemble, including the arbitrary many-active-amplitude azimuthal
branch. The physical modules produce literal complex rank-two
Gram amplitudes, twirl by conjugate local fourth-root phases,
combine sparse diagonal and nonnegative population remnants,
derive local Schmidt support isometries from the actual spectrum,
and extend to arbitrary mixed density operators. The explicit
sharpness and equality modules verify the maximally entangled
four-level witness and the Werner state. The spectral module gives
both actual ordered-spectrum conditions for absolute Schmidt number,
and local embedding establishes dimensionwise optimality.

The source closure also includes 93 shared interface/infrastructure
modules (the previously checked Schmidt-cone and separable-ball
development). The common endpoint definition block is duplicated
byte for byte in Statement.lean and Challenge.lean, which imports
only pinned Mathlib. Solution.lean imports the actual implementation
and never Challenge.lean. The seven deliberate Challenge placeholders
are excluded from the proof; no proof-side placeholders or new axioms.

Pinned Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
Use replay.sh with the pinned dependency-only path; CHECK_COMPARATOR=1
also attempts the standard isolated-kernel comparator. The precise
fresh replay and structural comparator receipts are in verification.
The source manifest records every file and provenance. No compiled
objects or dependency cache are distributed.

## Credit

Jaime Nistal directed the research; mathematical development,
independent AI audit and formalization were AI-assisted with
OpenAI Codex. Mathematical prior work is explicitly credited to
Lieven Clarisse, Abellanet-Vidal et al., Vidal–Tarrach, Terhal–Horodecki, and Gurvits–Barnum. This package
uses the attributed Apache-2.0 Gurvits–Barnum formalization from
Omega Institute at revision 421806efbc64ae57be75f35f051c07e8327d8b36,
as well as the earlier Conjecture Lab Schmidt-cone sources.
See THIRD_PARTY.md and thirdPartyLicense.txt. Bounded source search
did not identify an equivalent previously published k=2 theorem;
this is not an exhaustive priority claim. No author endorsement,
human peer review, or registry acceptance is asserted.

