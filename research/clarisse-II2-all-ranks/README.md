# A complementary-projection obstruction to optimal Schmidt witnesses

Complete disproof of Clarisse's 2005/2006 Conjecture II.2
([article preprint](https://arxiv.org/abs/quant-ph/0512012v1),
also [thesis Conjecture 2.4.2](https://arxiv.org/abs/quant-ph/0612072)), with a continuum
of counterexamples in every Schmidt rank k≥2. This concerns the original
symmetric diagonal filtered reduction-witness optimality statement,
independently of its apparent normalization typo.

For each k≥3 the unit Schmidt amplitudes (2,2,1,…,1)/sqrt(k+7)
in local dimension k+1 give a counterexample. At k=2 the four-level
state (4,4,1,1)/sqrt(34) gives exact conjectured optimum 4/119,
strictly below its actual random Schmidt robustness.

- [Full mathematical paper](paper/paper.pdf) ([LaTeX source](paper/paper.tex)).
- [Mathematical proof and provenance](PROOF-MATHEMATICAL.md).
- [Formal alignment and source attribution](formalization.yaml).
- [Exact verification receipts](verification/FINAL-VERIFICATION.md).
- [Challenge](Challenge.lean), [Solution](Solution.lean), [comparator](comparator.json).
- [Source build order](BUILD_ORDER.txt), [replay](replay.sh), [third-party notices](THIRD_PARTY.md).

The mathematical proof uses equality in the trace--rank inequality and
a four-index moment relation forced by complementary rank-one projections.
In the k≥3 family every maximizing filter is strictly positive; its
stationarity equations contradict that moment relation. For k=2 a
principal-minor inequality of the same saturated projection face fails.

The formal source uses the genuine finite-dimensional complex Schmidt
cone and real supremum/infimum of precisely the original normalized filter
and physical feasible-noise sets. The explicit k=3 case includes the
exact optimizer lambda and a true Hermitian 3-block-positive witness
separator while every conjectured filter evaluates nonnegatively.
This refutes II.2 for every k≥2, but not the distinct universal II.1 for k≥3.
No assertion of human peer review, author endorsement, or exhaustive
priority. Independent AI mathematical audits are included.

All project sources use module headers. For replay with the pinned Lean
and Mathlib dependency libraries, run ./replay.sh. Environment overrides
are documented in the script. The independent Challenge intentionally has
seven statement placeholders; the Solution and its full proof closure
have none.

Jaime Nistal, with AI-assisted mathematical research and formalization
by OpenAI Codex. Source license Apache-2.0, with prior attributions in
THIRD_PARTY.md and thirdPartyLicense.txt.
