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
