# Absolute PPT versus absolute separability

**Status: open. Updated 3 December 2026.** This is a living record of partial mathematical progress, not a solution or a claim of priority. The arguments below are mathematical proof sketches; they have not been independently formalized in Lean.

## Original question

For every density operator $\rho$ on $\mathbb C^m\otimes\mathbb C^n$, does positivity of the partial transpose of $U\rho U^*$ for **every** global unitary $U$ imply separability of $U\rho U^*$ for **every** global unitary? The converse is immediate. This is the absolute-PPT versus absolute-separability question, listed as [E19](https://open-quantum-problems.vercel.app/p/E19). The question is open in general, including the basic higher-dimensional setting. See Arunachalam, Johnston and Russo, [*Is absolute separability determined by the partial transpose?*](https://arxiv.org/abs/1405.5853), and Johnston and Patterson, [*The inverse eigenvalue problem for entanglement witnesses*](https://arxiv.org/abs/1708.05901), especially the spectral dual characterization.

## Partial result 1: APPT with singular actual partial transpose

**Claim.** If $\rho$ is APPT and its actual partial transpose $\rho^\Gamma$ has a kernel, then $\rho$ is separable. This addresses one orientation, not every orientation with the same spectrum.

**Argument.** Let $\psi\in\ker\rho^\Gamma$ be normalized, with nonzero Schmidt coefficients $s_1,\ldots,s_r$. The Hermitian operator $(|\psi\rangle\langle\psi|)^\Gamma$ has eigenvalues $s_i^2,\pm s_i s_j$, and zeros. Its pairing with $\rho$ vanishes and APPT makes this pairing globally minimal over the unitary orbit. Von Neumann rearrangement therefore forces commutation and reverse spectral assignment. Ties among nonzero Schmidt monomials cannot hide further freedom: interchange the allocations of two tied monomials and differentiate their difference along the Schmidt sphere. Both assignments are nonnegative and vanish at the chosen point. The distinct monomial gradients differ by a nonzero tangent vector, so the assigned eigenvalues must coincide.

If $r<\min(m,n)$, turning on a new Schmidt coefficient splits the zero eigenspace to first order into a nonconstant zero-sum list of positive, negative and zero derivatives. Reverse assignment would give a strictly negative derivative unless the eigenvalues assigned to this group were all equal. That block is consequently scalar and separable. If $r=m\le n$, the zero group lies in $\mathbb C^m\otimes B_{\rm out}$. The APPT test using equal Schmidt coefficients bounds its spectral ratio by $(m+1)/(m-1)$, placing it within the known separable spectral-ratio region (with the one-dimensional cases immediate).

In the occupied Schmidt core, the state is diagonal in the basis $|ii\rangle,(|ij\rangle\pm|ji\rangle)/\sqrt2$. Its partial transpose on the diagonal core is a positive semidefinite symmetric Z-matrix: the off-diagonal entries $b_{ij}$ are nonpositive by reverse assignment. For $\epsilon>0$, choose the strictly positive scaling vector $v=(M+\epsilon I)^{-1}\mathbf1$; the inverse is entrywise nonnegative. This allows allocation of the diagonal weights $|b_{ij}|v_j/v_i$ and $|b_{ij}|v_i/v_j$ to each pair. The original state decomposes, permitting $\epsilon$ diagonal noise, into two-qubit PPT (hence separable) blocks and diagonal product noise. Closure gives the assertion.

The invariant-state aspect is closely related to Johnston–MacLean, [pairwise completely positive matrices and conjugate local diagonal unitary invariant states](https://arxiv.org/abs/1807.06897). We are not claiming novelty over existing literature without a complete audit.

**Limitation.** A boundary spectrum can have other orientations with strictly positive partial transpose. Indeed, extreme APPT spectra give extreme operators at every orientation. The singular-orientation theorem does not give their convex hull, and cannot settle the original question by itself.

## Partial result 2: cofactor factorization and a class of entanglement witnesses

**Claim.** Consider a trace-one block-positive Hermitian operator $W$ on $\mathbb C^m\otimes\mathbb C^m$, $m\ge2$, with a Hermitian block $K$ on $\operatorname{span}\{|ii\rangle\}$ and arbitrary nonnegative populations $b_{ij}$ on the other basis vectors $|ij\rangle$, with no off-diagonal couplings in this second sector. Its spectrum is majorized by that of a rank-at-most-two pure partial transpose. In particular such a witness cannot detect entanglement of an APPT state, in any global orientation.

**Cofactor lemma.** For every orthogonal projection $P=VV^*$, with $V$ an $m$-by-$r$ isometry, there is a rank-one factorization $P=\sum_S w_Sw_S^*$ such that $\sum_S|w_{S,i}w_{S,j}|\le1/2$ for every $i\ne j$. Index $S$ by $(r-1)$-subsets; the entries of $w_S$ are the signed determinants of the rows indexed by $S\cup\{i\}$, and zero when $i\in S$. Cauchy–Binet gives the factorization. For a fixed pair $i,j$, Cauchy–Schwarz bounds the entrywise product sum by the geometric mean of the sums of squared minors containing exactly $i$ or exactly $j$. These families are disjoint and the total squared-minor sum is one, so their geometric mean is at most one half. Rank zero is immediate. Spectral decomposition into nested projections also gives covariance cost at most half the spectral width of a positive semidefinite matrix.

Product phase averaging realizes the coherent block $P$ with classical populations at most $1/2$ per ordered off-diagonal coordinate pair. Reciprocal scaling of the two local factors by positive ratios $r_i$ preserves the coherent block and changes the population upper bound to $r_i/(2r_j)$; nonnegative diagonal noise fills any residual budget.

**Spectral argument.** Write $N$ for the negative eigenvalue mass of $K$, $T_K=\operatorname{Tr}K\ge0$, and $T_B=\sum b_{ij}=1-T_K$. Apply block positivity to the separable test just constructed from the negative spectral projector of $K$:

$$
N\le\tfrac12\inf_{r_i>0}\sum_{i\ne j} b_{ij}r_i/r_j\le T_B/2.
$$

For any chosen population $b$, set $R=T_B-b$. When $b\ge R>0$, scaling its source coordinate bounds the infimum by $\min_{t\ge1}(b/t+Rt)=2\sqrt{bR}$. The zero residual case forces $N=0$. Otherwise $R>T_B/2\ge N$. Put $p_2=(1-\sqrt{1-4N^2})/2$, $p_1=1-p_2$. These estimates imply $R\ge p_2$ and $b\le p_1$ for every population. The total positive core mass is $T_K+N\le1-N\le p_1$. The top two positive eigenvalues have sum at most $p_1+N$: the only mixed case follows from $T_K+N+b=1+N-R$. All larger partial sums are bounded by the total positive mass $1+N$, with negative tails bounded by $-N$. These are precisely the majorization inequalities against the padded pure-PT spectrum $(p_1,N,p_2,0,\ldots,0,-N)$ (ordered decreasingly).

By the spectral dual characterization cited above, this excludes a whole structured family of witnesses, regardless of directed population cycles or the indefiniteness of the coherent block. The argument uses block positivity rather than assuming decomposability of the individual witness.

## Current gap and next direction

The more general locally diagonal orthogonal invariant class also permits couplings between $|ij\rangle$ and $|ji\rangle$. Both those pair blocks and the coherent block may have negative eigenvalues; they draw on shared population and diagonal budgets. Treating them independently double-counts these resources. An arbitrary witness need not have either invariance. Consequently neither partial result establishes the required general spectral cone inclusion, and **E19 remains unresolved**. The research target is a global joint spectral bound or an exact separating witness, rather than further isolated dimension-specific tests.

---

## Absolute PPT versus absolute separability: working update, 3 December 2026

**The [original problem](https://open-quantum-problems.vercel.app/p/E19) is open.** We can now construct separable decompositions for a larger class of *individual orientations* of absolutely PPT states. The argument below concerns a symmetry class, not arbitrary bipartite states or arbitrary orientations of a given spectrum. It is a mathematical proof sketch, not an independently reviewed or Lean-certified result. We make no priority claim.

**Setup.** Work in \(\mathbb C^d\otimes\mathbb C^d\), in the indicated product basis. Consider a positive operator unchanged by applying the same diagonal sign matrix on both local factors. It consists of a coherent block \(A\) on the vectors \(|ii\rangle\) and a two-dimensional block on each pair \(|ij\rangle,|ji\rangle\). Write \(p_{ij}\) for the population on \(|ij\rangle\) (\(i\ne j\)), and \(d_{ij}=\overline{d_{ji}}\) for the swap coherence between \(|ij\rangle\) and \(|ji\rangle\). Absolute PPT means that **every** global unitary conjugate has positive partial transpose.

### A phase lemma

A correlation matrix is *toroidal* if it is the covariance of a random vector whose coordinates have modulus one. If a complex correlation matrix \(C\) has positive-semidefinite comparison matrix (diagonal \(1\), off-diagonal entries \(-|C_{ij}|\)), then it is toroidal, including when its nonzero entries have phases that cannot all be removed by diagonal conjugation.

Here is the useful construction. Perron scaling turns the absolute edge entries into nonnegative edge weights of a graph with prescribed vertex capacities. In its extreme weight allocations every positive component is a tree or an odd unicycle: even cycles admit alternating perturbations, and a component with more edges than vertices has a nonzero signed perturbation in the kernel of its incidence matrix. Leaves can be removed by Schur complementation and reattached by a random sign at right angles to the parent phase. On a remaining cycle one can realize the scaled coordinate at vertex \(i\) as \(\xi_i-\gamma_i\xi_{i-1}\), with independent-sign edge variables along all but one edge. Neighboring signed vectors along this path are chosen at right angles, so the interior norms are fixed. The last edge has to satisfy \(|\xi-A|^2=|A|^2+f\) and \(|\xi-B|^2=|B|^2+f\), where \(f>0\) is its desired variance. Take \(\xi=tw\), where \(|w|=1\) and \(w\) is perpendicular to \(A-B\) in the real plane. The two equations coincide and their two real roots straddle zero. Choose their probabilities to give conditional mean zero; the conditional second moment is then \(f\). This preserves all required edge covariances while fixing both endpoint norms. Undo the scaling and take convex mixtures. For background on toroidal correlations, see [Girard et al.](https://arxiv.org/abs/2003.14405).

### A separability criterion that does not require the coherent block to be toroidal

Suppose \(p_{ij}\ge\sqrt{A_{ii}A_{jj}}\) for all \(i\ne j\). Suppose also that \(A=\mathbb E zz^*\) with the vector of powers \(b_i=|z_i|^2\) in every sample **majorized by the eigenvalues of \(A\)**: its largest \(j\) entries sum to at most the largest \(j\) eigenvalues for every \(j\), with equality of the total sums. Then absolute PPT implies this operator is separable.

Indeed, for each permutation of the coherent eigenvalues, diagonalize \(A\) in that order and rephase every two-dimensional block to make its swap \(-|d_{ij}|\). The global spectrum is unchanged. The coherent part of the resulting partial transpose is positive semidefinite by absolute PPT. Convexity now shows that the matrix with diagonal \(b\) and off-diagonal \(-|d_{ij}|\) is positive semidefinite for every admissible \(b\). Apply the phase lemma to the unit-diagonal normalization of the matrix with diagonal \(b\) and the original swaps. In each sample, local product vectors of modulus \(b_i^{1/4}\) on both sides realize the coherent phases of \(z\) and the swap phases simultaneously: choose the local phases to have the prescribed sum and difference, then average the product projector over equal local diagonal signs. This gives the desired core and swaps. Zero entries cost nothing and can be dropped. The expected population needed at \(ij\) is \(\mathbb E|z_i z_j|\le\sqrt{A_{ii}A_{jj}}\); the remaining nonnegative diagonal population is separable.

**An unrestricted-dimension example of the criterion:** it applies to every \(A=cI+B\), \(c\ge0\), \(B\ge0\) of rank at most two, with arbitrary eigenvectors and swap graph. To see the rank-two assertion, normalize \(B\) to trace one and use the Bloch sphere of its support. Let \(r_0\) be its Bloch vector, \(t=|r_0|\), and \(a=(1+t)/2\) its larger eigenvalue. Each compressed coordinate projector has the form \(h_i(I+n_i\cdot\sigma)/2\), with \(0\le h_i\le1\) and \(\sum h_i=2\). Only indices with \(h_i>a\) can violate the desired cap \(a\); there are at most three. Choose a chord through \(r_0\) perpendicular to the normals of the first two such indices, or all if there are fewer. Their probabilities stay unchanged and at most \(a\). If a third index exists, the fixed first two probabilities sum to at least \((1-t)(h_1+h_2)/2\ge 1-a\), so the third is at most \(a\) as well. The two chord endpoints yield the required ensemble. Adding \(cI\) preserves the property: for each \(z_i\), add an independent random sign times a complex vector of length \(\sqrt c\) perpendicular to \(z_i\). This adds \(c\) to each squared modulus, \(cI\) to the covariance, and \(c\) to every eigenvalue.

**What remains.** We do not know that every coherent matrix admits the required ensemble. Even if it did, small offcore populations and orientations without diagonal-sign symmetry would remain. This is progress on how coherences share a separable decomposition, not a resolution of the absolute-PPT question.

---

## 3 December 2026: an open neighborhood of the rank-deficient APPT spectrum

[Working proof of the fixed-dimension endpoint theorem](absolute-ppt-rank-deficient-end-20261203.md). The argument proposes absolute separability of every APPT spectrum sufficiently close to rank deficiency, in every fixed pair of dimensions and every orientation. A separate mathematical AI review found no fatal gap. The cutoff depends on dimensions, and spectra bounded away from this endpoint remain open. Not Lean-verified or a full resolution.

### 3 December 2026: two exact extreme-spectrum questions

The general rectangular padding converse and the classification of extreme points added by sorting, both asked in Ahiable–Kothakonda–Winter §5.1, are proved in all complex dimensions. The actual physical partial-transpose bridge, full padding iff and sorting theorem passed independent fresh 27-module replay with standard axioms. See [the mathematical proof](akw-physical-geometry-evidence/PROOF.md) and [reproducible sources](akw-physical-geometry-evidence/README.md). This is progress on the extreme-spectrum structure, not a solution of APPT = absolute separability.

### 3 December 2026: a related ordinary-PPT distance theorem

The [ordinary-PPT sharp distance proof](ppt-ball-contact-replay/PROOF-NOTES.md) settles the exact infimum of Hilbert–Schmidt distance to the maximally mixed state for PPT-entangled states in every local dimension m,n≥3. It is the classical separable-ball radius, 1/√[mn(mn−1)], never attained, even if both the density matrix and its partial transpose must be positive definite. [Strict sources and replay](ppt-ball-contact-replay/README.md) include the constructive family, the credited prior Gurvits–Barnum lower-bound formalization and the actual complex state/cone bridge; independent clean 22-module replay passed. The original distance question dates to Bandyopadhyay–Roychowdhury (2004). The witness and seed are due to Miller–Olkiewicz; this is a sharp geometric consequence, not a novelty claim about the witness. The contact-orbit converse in the write-up is hand mathematics only. No claim for local dimension two or for APPT = absolute separability.

### 3 December 2026: exact contact classification and paper

The earlier ordinary-PPT distance theorem now has a complete independently replayed contact classification. For every finite complex bipartite system with both local dimensions at least three, the nearest points in the closure of the PPT-entangled states, at the classical Gurvits–Barnum radius, are exactly the normalized complements of product rays. The same holds for the closure of states whose own matrix and partial transpose are positive definite. Entangled-ray complements instead have a relative separable neighborhood in the positive semidefinite cone.

Read the [six-page mathematical manuscript](../papers/ppt-ball-contact/paper.pdf) ([LaTeX](../papers/ppt-ball-contact/paper.tex)), the [complete mathematical contact proof](ppt-ball-contact-complete/CONTACT-CLASSIFICATION.md), and the [57-module formal proof and replay](ppt-ball-contact-complete/README.md). A fresh independent replay passed on all 57 modules, including the literal physical Hilbert–Schmidt contact theorem, with only the standard three axioms. Sources, witness and formalization predecessors are explicitly credited. This supersedes the earlier note's informal-only converse; it does not settle the 2×n case or absolute PPT versus absolute separability. No registry or human-review claim.

## 3 December 2026: universal Schmidt-number-two purity ball

A completed related theorem establishes that every positive semidefinite complex operator X on a finite bipartite Hilbert space satisfies Schmidt number ≤2 whenever its squared Frobenius distance from the identity is ≤2. Thus any density operator of total dimension D>2 and purity at most 1/(D−2) has Schmidt number at most two after every global unitary transformation.

The physical finite-sum cone, separation argument, radius theorem and absolute-purity corollary have passed strict Lean verification with only the three standard axioms; the five new modules were also freshly replayed against previously verified dependencies. This is a sufficient universal bound, not an optimality result or a solution of the absolute-PPT conjecture.

- [Paper (PDF)](../papers/schmidt-two-purity-ball/paper.pdf) · [LaTeX](../papers/schmidt-two-purity-ball/paper.tex)
- [Exact Lean source, prior-work credit and reproduction instructions](schmidt-two-purity-ball/README.md)
- [Verification checkpoint](schmidt-two-purity-ball/REPLAY-RECEIPT.md)

### Version 2: every Schmidt number k

The preceding Schmidt-number-two result now extends to every integer k≥1 and arbitrary finite complex bipartite systems. If X is PSD and its squared Frobenius distance from the identity is at most k, it has Schmidt number ≤k. Consequently, for a trace-one PSD state with total dimension D>k and purity ≤1/(D−k), all global unitary conjugates have Schmidt number at most k. This is a sufficient bound, not sharpness or a resolution of Clarisse's separate white-noise conjecture.

- [Version 2 paper (PDF)](../papers/schmidt-k-purity-ball/paper.pdf) · [LaTeX](../papers/schmidt-k-purity-ball/paper.tex)
- [Exact 92-module source and verification](schmidt-k-purity-ball-v2/README.md); independent mathematical audit and fresh 11/11 new-module replay against strict dependencies passed.
- [Version 1 (k=2)](../papers/schmidt-two-purity-ball/paper.pdf) and [its original certificate](schmidt-two-purity-ball/README.md) remain unchanged.
