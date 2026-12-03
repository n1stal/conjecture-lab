# Exact asymptotic volumes of absolutely separable and absolutely PPT spectra

**Result (3 December 2026).** At every fixed local dimension m >= 2 as the
other dimension n tends to infinity, if q=m(m-1)/2 and p=m(m+1)/2, then

- V_AS / V_CAS -> q^q p^p / (q! p!)
- V_APPT / V_CAS -> q^q p^p / (q! p!)
- V_AS / V_APPT -> 1.

All volumes are **uniform Euclidean relative volumes in the literal
unordered eigenvalue probability simplex**, not volumes sampled from a
matrix ensemble. The first D-1 independent eigenvalues give a common
constant affine Jacobian relative to the Euclidean trace-one hyperplane;
it cancels in every normalized volume. AS means all global complex
unitary conjugates are actual finite nonnegative mixtures of product
projectors; APPT means all have positive partial transpose. CAS is the
prior exact spectral ratio characterization. This answers the exact
asymptotic-ratio alternative in Tran (2026), Section 8, at each fixed m.
It does not assert fixed-dimensional AS=APPT or exact finite volumes.

[Written paper (PDF)](paper/paper.pdf) · [TeX source](paper/paper.tex) ·
[Source and prior-art notes](PRIOR-ART.md).

## Reproduce
The literal endpoint is
`AbsoluteVolume.full_uniform_spectral_volume_limits` in
[`lean/VolumeFull.lean`](lean/VolumeFull.lean). Supporting endpoints are
`AbsoluteVolume.spectralCAS_ratio`, `AbsoluteVolume.full_ordered_volume_eq`,
`AbsoluteVolume.literal_ordered_volume_limits` and
`AbsoluteVolume.exact_AS_APPT_CAS_volume_limits`.

Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. This
source-only package contains 98 local modules, including 28 new
Volume modules plus attributed inherited prerequisites. It contains no
compiled objects. To build using the pinned dependency manifest, install
Lean via elan, then fetch the Mathlib cache with `lake exe cache get`;
`lake build` builds every local module. For strict independent source
replay (one process, warnings are errors), run `./replay.sh`. This
derives a dependency-only Lean path from the local Lake packages; it does
not reuse any proof olean from this project. To use an existing exact
pinned dependency cache, set `MATHLIB_LEAN_PATH` to its dependency-only
colon-separated paths. `LEAN` can name the Lean 4.36.0 binary explicitly.
`BUILD_ORDER.txt` lists the complete local import closure;
`MANIFEST.tsv` supplies source hashes/provenance.

**Strict fresh replay:** 98/98 local modules PASS, only the three
standard Lean axioms. See [verification record](verification/FINAL-VERIFICATION.md)
and [full replay log](verification/full-replay.log).

## Disclosure
Jaime Nistal; research and formalization with substantial OpenAI Codex
assistance. Mathematical/source-fidelity audits by another AI-assisted
worker accompany the paper. There is no human peer-review assertion.
The source question and prior volume formulas are explicitly credited.
No external affiliation or endorsement is implied.
