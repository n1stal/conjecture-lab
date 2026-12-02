# Recognition of Q-graphs is NP-complete, even at degree six and least eigenvalue −3

Jaime Nistal (research direction); Codex (AI-assisted mathematical work and Lean formalization).

## Source question and scope

Domingos M. Cardoso, *A survey on graphs with convex quadratic stability number*, [arXiv:1811.05516v1](https://arxiv.org/abs/1811.05516v1), §4, asks about polynomial-time recognition of the class of convex-QP stability graphs, or Q-graphs. For a graph G with at least one edge, let A be its symmetric adjacency matrix, t = −λ_min(A) > 0, and
[
ν(G)=\max_{x\ge0}\{2\mathbf 1^Tx-x^Tx-x^TAx/t\}.
]
It is a Q-graph iff ν(G)=α(G), the independence number. For regular graphs this is equality in Hoffman's ratio bound.

We show recognition is NP-complete, already among 6-regular graphs having least eigenvalue −3. In particular the source's polynomial-time recognition question has the answer **if and only if P=NP**.

The Lean theorem checks the complete reduction equivalence and exact graph, eigenvalue, and optimum parameters. The complexity classification then uses the cited NP-completeness theorem for linear cubic 3-dimensional matching and the polynomial-time arguments below; it is **not** a claim that the NP class or that prior complexity theorem has itself been formalized in Lean. This result is separate from the cyclic Latin-square counterexamples to Cardoso's adverse-graph conjecture.

## 1. Input and construction

Use the NP-completeness of linear 3-connected 3DM-E3, the k=3 case of Corollary 8.4 in Janosch Döcker, Britta Dorn, Hannah Van Santvliet, and Katrin Willger, *Connecting k-Dimensional Matching and Exact Cover by k-Sets*, [arXiv:2611.31145v1](https://arxiv.org/html/2611.31145v1), §8. An instance has three disjoint coordinate parts of size N, with tuples T meeting each part in one element. Every coordinate element lies in exactly three tuples, and two different tuples agree in at most one coordinate. The matching question is whether a subcollection uses every coordinate element exactly once. The additional 3-connectedness requirement from the cited NP-complete subclass is not needed for the reduction.

Each part has N elements and every fiber has size three, so |T|=3N. We may assume N>0; empty instances are trivial. Label the parts by three separate copies of a common N-element set P.

Construct the conflict graph G with vertex set T. Distinct tuples are adjacent iff they agree in at least one coordinate. Each tuple belongs to three coordinate fibers, each containing two other tuples. By linearity, the three pairs of neighbors are disjoint. Thus G is 6-regular.

The construction takes polynomial time: compare all pairs of tuples and their three coordinates to write the adjacency matrix. No numerical eigenvalue computation or optimization is necessary.

## 2. Least eigenvalue exactly −3

Let B have rows indexed by coordinate elements and columns indexed by tuples, with B_{p,t}=1 iff p occurs in t. Each column has exactly three ones. Two different columns have inner product 1 precisely when their tuples conflict, otherwise 0 by linearity. Consequently

    BᵀB = 3I + A.

This proves λ_min(A) >= −3. Moreover B is square, with 3N rows and 3N columns. The sum of its rows in each coordinate part is the same all-ones row. As N>0, equality of the first two such sums is a nontrivial row dependence. Therefore B is singular and some nonzero x satisfies Bx=0. Then Ax=−3x, giving equality.

In Lean, the fiber sums define the actual linear map B; the same row-sum identity shows that the map cannot be surjective, and equal finite dimensions provide a nonzero kernel element. The squared fiber-sum identity certifies the Rayleigh lower bound for every real vector. These are exact eigenvalue certificates, not approximations.

## 3. Quadratic optimum exactly N

Write y_p = (Bx)_p. The sum of all 3N fiber sums is three times the sum of the tuple coordinates x_t. Using the preceding identity,

    2 1ᵀx − xᵀx − xᵀAx/3
      = N − (1/3) Σ_p (y_p−1)².

This is at most N for every real x. It attains N at x_t=1/3 for every tuple t, since every fiber has size three and hence all y_p=1. The attaining vector is nonnegative. Thus ν(G)=N with an exact primal and global upper certificate.

## 4. Equivalence

An independent set of G is exactly a family of tuples with distinct values in every coordinate. In particular any independent set has size at most N, by projecting to the first part. A family of N such tuples uses each element of each of the three parts exactly once, because each of its three coordinate projections is injective between sets of equal size N. Conversely a perfect matching gives such an independent set. Thus

    G is a Q-graph  iff  α(G)=ν(G)=N
                    iff  the matching instance has a perfect matching.

The Lean theorem `Cardoso.MatchingReduction.Instance.reduction_parameters` checks all these parameters and the biconditional for arbitrary finite input types satisfying the source incidence conditions. It uses Mathlib's actual `SimpleGraph` and `indepNum`. The only permitted axioms are propext, Classical.choice, and Quot.sound. There are no admitted lemmas in the solution.

## 5. Complexity conclusion

Corollary 8.4 of the cited matching paper implies NP-hardness under polynomial many-one reductions, even for the restricted 6-regular least-eigenvalue −3 class.

The restricted recognition language is in NP: the degree condition can be checked directly, and λ_min=-3 iff A+3I is positive semidefinite and singular. Both tests on an integer symmetric matrix take polynomial time by exact rational elimination. For this regular subclass ν=|V|/3, by the same complete-square argument with the constant vector x=1/3 (equivalently, Cardoso's equation (12)). The certificate is an independent set of |V|/3 vertices.

The full recognition language is also in NP. Cardoso's Theorem 3.2 states that for graphs with at least one edge, Q membership is equivalent to the existence of an independent set S such that every vertex outside S has at least −λ_min(A) neighbors in S. Given S, compute the integer d=min_{v∉S}|N(v)∩S|; the spectral condition is exactly positive semidefiniteness of A+dI. Thus the same exact polynomial-time PSD test suffices. Edgeless graphs can be treated separately according to the conventional trivial extension of the class and do not affect complexity.

For completeness, an exact PSD test on a symmetric rational matrix chooses a nonzero diagonal pivot. A negative diagonal means failure. A positive diagonal pivot permits elimination by a Schur complement (congruence preserves positive semidefiniteness). A zero diagonal with a nonzero off-diagonal entry means failure, by a two-coordinate vector of suitable sign. A zero row and column may be removed. This process takes polynomially many rational arithmetic operations; entries of Schur complements are ratios of subdeterminants, of polynomial bit length by Hadamard's bound. Singularity is likewise checkable by elimination.

Therefore full Q recognition and recognition already on 6-regular graphs with λ_min=-3 are NP-complete. In particular a polynomial-time algorithm for all Q-graphs exists iff P=NP. This is a complexity classification, not a proof that P differs from NP.

## Prior art and attribution

Cardoso's survey (2018), §3–4, gives the Q characterization and explicitly identifies polynomial-time recognition as open. Cardoso's later publicly available slides *The class of graphs with convex-QP stability number* also distinguish the known NP-hard general regular-set problem from this open Q-specific recognition question. The regular-set hardness alone does not fix the spectral parameter required for Q membership.

The reduction uses the newly available linear cubic matching hardness result of Döcker et al. (2026), Corollary 8.4, as an essential cited input. A bounded literature search through 2026-12-02 for prior Q-recognition hardness and Hoffman-bound tightness recognition found no prior result giving this classification, but this is not a guarantee of novelty. The graph reduction and its exact spectral/QP proof are given here independently; no author endorsement or human peer review is claimed.
