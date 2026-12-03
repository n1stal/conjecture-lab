# Purity balls of bounded absolute Schmidt number

Version 2 (3 December 2026). The complete mathematically typeset proof,
definitions, references and comparisons are in [paper.pdf](paper/paper.pdf)
(with [TeX source](paper/paper.tex)). The exact Lean endpoints are in
[SNkComplete.lean](SNkComplete.lean).

Let C_k be the cone of finite nonnegative sums of projectors onto vectors
that are sums of at most k product tensors. For every PSD operator X on
any finite complex bipartite space,

    ||X-I||_F² ≤ k  ⇒  X ∈ C_k, for every integer k ≥ 1.

For trace-one ρ of total dimension D>k, the purity condition
Tr(ρ²)≤1/(D-k) implies UρU†∈C_k for every global unitary U. This follows
by positive rescaling with c=1/Tr(ρ²), for which
||cρ-I||_F²=D−1/Tr(ρ²), and unitary invariance.

## Proof roadmap

1. The unit Schmidt-rank-at-most-k vectors form a compact set. Their
   projectors generate a compact trace-one convex base. The resulting
   closed cone admits strict Hermitian separation if X is outside it.
   The separating witness is k-block-positive.
2. If B is separable, the Gram matrix of a k-block-positive witness H
   evaluated on a finite product-vector frame for B has nonnegative
   principal minors of orders at most k. Sylvester's rectangular
   determinant identity transfers their elementary symmetric sums to
   HB. When H and B commute the eigenvalues of HB are real.
3. The Gurvits–Barnum radius-one theorem supplies a family of commuting
   separable tests B near the identity. For k=2, three tests give a
   spectral concentration lemma and a decomposition of every normalized
   detecting witness into a positive semidefinite part and a part whose
   squared Frobenius norm is at most half its trace squared.
4. For k≥3, real-rooted polynomial differentiation gives deletion and
   strictness in the signed elementary-symmetric cone. A generating
   polynomial identity gives an effective-rank inequality under the
   no-clipping condition.
5. Project the all-ones eigenvalue list of the identity onto the
   nonnegative spectral hyperplane orthogonal to the witness list.
   If at least one coordinate is clipped, use one GB hole test and
   successive deletion to contradict squared distance <k. If none
   is clipped, an optimized commuting GB test produces a transformed
   spectrum violating the same effective-rank inequality.
6. The universal radius theorem follows; the k=1 case is prior GB, and
   the large-k case follows from the spectral decomposition and expansion
   of an arbitrary vector into product tensors along a local basis.

The paper gives all estimates and the complete argument. The Lean
development uses the actual physical tensor-ray definition and all
finite local index types; the three exact public endpoints and verification
instructions are in README.md.

## Prior work and limitations

Gurvits–Barnum (2002), [arXiv:quant-ph/0204159](https://arxiv.org/abs/quant-ph/0204159),
is a prior theorem and explicit proof input. The Omega Institute's
Apache-2.0 formalization is credited in THIRD_PARTY.md.
Mallick et al. [arXiv:2604.02439](https://arxiv.org/abs/2604.02439)
§VI poses the largest-ball question, of which we establish a lower bound.
Related criteria: Abellanet-Vidal et al.,
[Quantum 10, 2260 (2026)](https://doi.org/10.22331/q-2026-11-06-2260)
and An–Lee [arXiv:2609.34255v2](https://arxiv.org/abs/2609.34255v2).
This neither establishes optimality nor settles Clarisse's white-noise
ray conjecture or the APPT=AS conjecture. No human peer-review claim.


## Version 3: strict dimension-uniform improvement

For each fixed integer k≥2 there is one positive epsilon_k, independent of both local dimensions, such that every physical PSD X with squared Frobenius distance from I at most k+epsilon_k has Schmidt number at most k. Equivalently, when D>k+epsilon_k, purity at most 1/(D-k-epsilon_k) certifies the same bound after every global unitary. The complete written proof, including the finite moment inequality, all-hole cone collar and every clipping stratum, is in [paper.pdf](paper/paper.pdf) (see Section 8). This is a radius lower bound, not a claim of sharpness, a solution of the APPT-AS problem, or a resolution of Clarisse’s distinct ray conjecture. The actual formal endpoint module is StrictAllRadius.lean; the recovered complete 157-module dependency closure and Solution wrapper check with exactly the three standard axioms. Both proof and formal checks have undergone independent AI review, not human peer review.
