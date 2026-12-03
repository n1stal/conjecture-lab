# Absolute-negativity versus absolute k-reduction: full counterexample family
3 December 2026. Mathematical candidate, pending independent audit and exact
Lean replay. No publication claim. This is the **spectral** inclusion question,
not the previously refuted ordinary, non-spectral containment.

**Exact source.** J. Abellanet-Vidal, G. Müller-Rigat, A. Rico, A. Sanpera,
"Bounding the entanglement of a state from its spectrum",
Quantum publication DOI 10.22331/q-2026-11-06-2260,
https://quantum-journal.org/papers/q-2026-11-06-2260/pdf/ §5.4 p13,
arXiv:2604.02420v4. Definition 2/Eq7 defines negativity through the trace
norm of the physical partial transpose. Definition 9 and Eq37 define
PREDFS_k by positivity of rho_A ⊗ I − rho/k on the entire global unitary
orbit. §5.4 explicitly leaves the NEGFS_{(k−1)/2} ⊆ PREDFS_k inclusion open.

Prior: The Omega Institute's trureturing project had already refuted the
ORDINARY non-FS question (issue #17440), and its published dossier explicitly
states that the spectral FS inclusion, with the global-unitary quantifier,
was not addressed and remains open:
https://www.trureturing.org/research/abellanet-vidal-muller-rigat-rico-sanpera-2026-negativity-reduction-inclusion/
(scope assessment, lines 109–113 when accessed 3 December 2026). Cite this
prior refutation, not an independent novelty claim for ordinary NEG⊆PRED.
Bounded primary and repository searches for the spectral containment and
terms NEGFS PREDFS found no earlier spectral counterexample. Not exhaustive.

## Theorem

For every integer 2≤k<m≤n there is a bipartite density matrix rho on
C^m ⊗ C^n whose negativity after EVERY global unitary U is strictly below
(k−1)/2, but (id⊗RED_k)(rho) is not positive semidefinite. Thus the
published FS inclusion fails in every nontrivial admissible dimension,
including m=k+1. The construction can be made strictly positive definite.

Index the two bases starting at 0. Define psi=(1/sqrt(k+1)) Σ_{i=0}^k |ii>,
and P=|psi><psi|. Let Q be the orthogonal projection onto the product basis
vectors |ij> with i≥k, except the one pair (k,k). These vectors are
orthogonal to psi. Put s=n(m−k) and rho=(P+Q)/s.

P,Q are orthogonal projections; rank P=1, rank Q=s−1, hence P+Q is a
rank-s orthogonal projection. rho is positive, trace one and purity 1/s.

For any global unitary U, the physical partial transpose is an isometry
in Frobenius norm (it permutes matrix entries, independent of basis
indices). The Hermitian trace norm obeys Cauchy–Schwarz on its mn real
eigenvalues. Consequently
    N(U rho U*) ≤ (sqrt(mn/s)−1)/2
                = (sqrt(m/(m−k))−1)/2
                ≤ (sqrt(k+1)−1)/2 < (k−1)/2,
since m≥k+1 and k²>k+1 for k≥2. This uses the actual trace norm on every
unitary conjugate, not a particular orientation or state proxy.

To check reduction failure, use v=Σ_{i=0}^{k−1}|ii>+t|kk>,
where t=1/[n(k+1)]>0. Let X=P+Q, so rho=X/s. Its reduced Alice marginal
is diagonal: for i<k it has value 1/(k+1), at i=k value n−1+1/(k+1),
and for i>k value n. Since Qv=0,
    <v,(Tr_B X⊗I) v> = k/(k+1)+(n−1+1/(k+1))t²,
    <v,Xv> = (k+t)²/(k+1).
Hence
    <v,(Tr_B X⊗I−X/k) v>
      = −2t/(k+1)+(n−1+(k−1)/(k(k+1)))t²
      < −t/(k+1)<0.
Indeed the bracket is strictly below n, and nt²=t/(k+1).
Division by s preserves the strict violation; the identity global unitary
therefore already falsifies PREDFS_k.

For the optional full-rank strengthening, let gamma=1/[s n(k+1)^2] and
epsilon=gamma/4. Then 0<gamma≤1, and the above test on rho is <−gamma.
Set rho_e=(1−epsilon)rho+epsilon I/(mn), a positive-definite density.
Purity is (1−epsilon)^2/s+(2epsilon−epsilon²)/(mn)≤1/s, so exactly
the same uniform negativity bound holds. The additional reduction
on the identity contributes
    epsilon (1/m−1/(kmn)) ||v||² ≤epsilon,
because ||v||²=k+t²≤k+1≤m. Thus the test on rho_e is
<−(1−epsilon)gamma+epsilon ≤−gamma/2<0.

More broadly, even for k=1 the same mixed projection construction
violates ordinary/absolute k-reduction and obeys the bound
(sqrt(m/(m−k))−1)/2. For every fixed k≥1 and every gamma>0, by taking
m,n sufficiently large, the absolute negativity can be below gamma
while k-reduction fails. Thus no positive dimension-free threshold
on absolute negativity alone guarantees absolute k-reduction, though
the exact zero threshold at k=1 is the familiar PPT case.

The source's nontrivial domain is 2≤k<min(m,n); k≥min(m,n) reduction
cannot detect Schmidt numbers above the smaller dimension. The k=1
zero-negativity implication is classical PPT⇒reduction. We make no
claim about a converse containment of PREDFS in NEGFS, or actual SNFS
classification. This is a disproof of the explicit pending spectral
containment, not a numerical/hillclimb case.
