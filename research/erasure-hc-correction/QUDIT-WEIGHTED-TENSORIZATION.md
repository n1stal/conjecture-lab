# Sharp integer-output tensorization of biased qudit erasure hypercontractivity

Private mathematical research checkpoint, 2026-12-03. This extends the exact source correction in `PROOF.md`. No external publication or priority claim. All results in this note are mathematical, not yet fully Lean-checked. The full original qubit Case 1 negation is separately strict Lean in `lean/FullStatement.lean`.

## Source question and prior method

Bao, Dong, Ou, Yao [arXiv:2311.14321v2](https://arxiv.org/html/2311.14321v2), §1.3 open questions 1, 3, 4, asks about the p>2 regime, exact tensorization in arbitrary local dimension, and weighted norms with non-fixed state. The CWI author manuscript linked to DOI [10.1109/TIT.2025.3566485](https://doi.org/10.1109/TIT.2025.3566485) preserves these questions. The primary follow-on Dong, Gao, Ou, Yao, Zhou [arXiv:2606.17729v3](https://arxiv.org/html/2606.17729v3), §1.4, explicitly mentions extending tensorization to quantum erasure channels. Its Theorem 3.3 is integer-exponent Schatten norm compression via cycle expansion and Hölder; Theorem 3.7 uses that technique for positive off-diagonal scaling (PODS) channels at fixed weighted state. We credit these authors and reuse their cycle-expansion mechanism, adapting it to the rectangular direct-sum erasure output and a changed reference state. The result below is **exact arbitrary-dimensional and biased erasure tensorization at p=2, every integer q≥2**. It does not settle exact general real-exponent tensorization or answer the source's much broader weighted-channel question for arbitrary channels.

## 1. The exact heterogeneous weighted theorem

For a full-rank density matrix σ on C^d and p≥1, set

\[
 \|A\|_{\sigma,p}=\|\sigma^{1/(2p)} A\sigma^{1/(2p)}\|_p,
\]

where the right side is the ordinary unnormalized Schatten norm. Thus σ=I/d gives the normalized Schatten norm. For s∈(0,1), use the unscaled completely positive unital expanding erasure map

\[
 \mathcal E_{\sigma}(A)=A\oplus\operatorname{Tr}(\sigma A),\qquad
 \omega_{s,\sigma}=s\sigma\oplus(1-s).
\]

The output reference state ω is NOT the same state as σ and is on dimension d+1. This is precisely the weighted Heisenberg-direction analog of the expanding map D in Bao et al.; the physical Schrödinger erasure map is obtained after restoring the probability weights (in the uniform input source). Crucially, the weighted q norm of E(A) is

\[
 \|\mathcal E_\sigma(A)\|_{\omega_{s,\sigma},q}^q
 =s\|A\|_{\sigma,q}^q+(1-s)|\operatorname{Tr}(\sigma A)|^q.
\]

For a finite list of local sites `i=1,…,n`, take arbitrary dimensions d_i≥1, full-rank σ_i and individual retentions s_i∈(0,1), input state Σ=⊗_i σ_i, output Ω=⊗_i ω_{s_i,σ_i}, and map E=⊗_i E_{σ_i}. For any integer q≥2 define the exact induced norm

\[
 K_i=\sup_{A\ne0}\frac{\|\mathcal E_{\sigma_i}(A)\|_{\omega_{s_i,\sigma_i},q}}{\|A\|_{\sigma_i,2}}.
\]

**Theorem.** For every such heterogeneous list, the product induced norm is exactly

\[
 \sup_{X\ne0}\frac{\|\mathcal E(X)\|_{\Omega,q}}{\|X\|_{\Sigma,2}}=\prod_i K_i. \tag{A}
\]

In particular single-site weighted (2,q) contraction is if-and-only-if for contraction of every positive tensor power, without any local dimension or stationarity restriction beyond the displayed erasure map. This is exact, not an asymptotic/norm upper-factor estimate. The limiting cases s=0 and s=1 in the weighted expression follow by continuity or direct block formulas (even though the output reference is then nonfaithful).

### Proof: preliminary positivity and integer cycle bound

A weighted induced Schatten norm of a CP map equals the ordinary induced norm of the CP conjugated map, with input conjugation by σ^(−1/(2p)) and output by ω^(1/(2q)). For ordinary induced CP norms a PSD input achieves the supremum (Watrous, *Notes on super-operator norms induced by Schatten norms*, 2005; Bao et al. Lemma 3.1). A direct proof uses the PSD 2×2 block matrix `[[|A*|,A],[A*,|A|]]` and CP preservation of its positivity. Factor its output offdiagonal block as B^(1/2) C D^(1/2) with contraction C; Schatten Hölder implies `||offdiag||_q²≤||B||_q||D||_q`, while both input diagonal Schatten p norms equal `||A||_p`. We use this at every induction layer, so the hypothesis also applies to non-Hermitian offdiagonal blocks.

If Z is a PSD block matrix with blocks Z_ij and q a positive integer ≥2, set M_ij=||Z_ij||_q. M is a real symmetric entrywise nonnegative matrix, but need not be PSD when d≥3. Expansion gives

\[
 \operatorname{Tr} Z^q
 =\sum_{i_1,\ldots,i_q}\operatorname{Tr}(Z_{i_1i_2}\cdots Z_{i_qi_1})
 \le\sum_{i_1,\ldots,i_q}\prod_{j=1}^{q}\|Z_{i_j i_{j+1}}\|_q
 =\operatorname{Tr}M^q\le\operatorname{Tr}|M|^q.\tag{B}
\]

The first inequality is the real part bounded by absolute value and generalized Schatten Hölder. The last inequality holds for a real symmetric matrix by its real eigenvalues; even q gives equality, odd q uses `λ^q≤|λ|^q`. We retain the **middle** trace expansion when comparing entrywise nonnegative matrices: for `0≤M_ij≤N_ij`, `Tr M^q≤Tr N^q` because every cyclic monomial has nonnegative factors. We do not assert Schatten norm monotonicity under arbitrary entrywise order, and do not assume M PSD. This is the essential distinction for d≥3 and odd q.

### Proof of (A)

Lower bound: tensor products of single-site maximizing matrices achieve the product norm, since weighted Schatten norms multiply on tensor products. Equivalently use near-maximizers; compactness also gives attainment for full-rank reference states.

For the upper bound induct on number of sites. The n=1 case is definition. Separate one site (σ diagonal in an orthonormal eigenbasis with eigenvalues λ_i>0, sum λ_i=1; unitary covariance permits this choice). Denote the remaining input and output states by Σ' and Ω', remaining erasure map by E', and product of their single-site constants by K. Let the full input X=[X_ij] be PSD. The retained output block before q-weighting is Y=[E'(X_ij)]=[Y_ij], PSD by complete positivity. The erased block is `sum_i λ_i Y_ii`; it is PSD. Weighted qth output norm is consequently

\[
 s\operatorname{Tr} Z^q+(1-s)\left\|\sum_i\lambda_i Y_{ii}\right\|_{\Omega',q}^q,
 \quad Z_{ij}=(\lambda_i\lambda_j)^{1/(2q)}\Omega'^{1/(2q)}Y_{ij}\Omega'^{1/(2q)}.
\]

Set a_ij=||Y_ij||_{Ω',q}, b_ij=||X_ij||_{Σ',2}. Both arrays are symmetric and entrywise nonnegative (the weighted norm is invariant under adjoint). The induction hypothesis gives a_ij≤K b_ij for every block. Let B=[b_ij]. Apply (B) to Z and then monotonicity of the nonnegative cyclic monomials, without replacing the first trace by a Schatten norm prematurely:

\[
 \operatorname{Tr}Z^q\le\operatorname{Tr}\bigl[\sigma^{1/(2q)}a\sigma^{1/(2q)}\bigr]^q
 \le K^q\operatorname{Tr}\bigl[\sigma^{1/(2q)}B\sigma^{1/(2q)}\bigr]^q
 \le K^q\|B\|_{\sigma,q}^q.
\]

For the erased block, the triangle inequality gives

\[
 \left\|\sum_i\lambda_iY_{ii}\right\|_{\Omega',q}
 \le\sum_i\lambda_i a_{ii}\le K\sum_i\lambda_i b_{ii}=K\operatorname{Tr}(\sigma B).
\]

Adding the two branch bounds, the weighted qth norm is at most

\[
 K^q\left(s\|B\|_{\sigma,q}^q+(1-s)|\operatorname{Tr}(\sigma B)|^q\right)
 =K^q\|\mathcal E_\sigma(B)\|_{\omega_{s,\sigma},q}^q
 \le K^q K_1^q \|B\|_{\sigma,2}^q.
\]

Although B need not be PSD, the one-site induced inequality is for **all matrices**, so it applies. Finally weighted Frobenius compression is exact in all dimensions:

\[
 \|B\|_{\sigma,2}^2=\sum_{ij}(\lambda_i\lambda_j)^{1/2}\|X_{ij}\|_{\Sigma',2}^2
 =\|X\|_{\sigma\otimes\Sigma',2}^2.
\]

This is just the sum of squared absolute entries of the weighted matrix. We conclude for PSD X by the displayed bounds, and for all X by the CP positivity reduction above. This completes induction.

## 2. Exact scalar threshold in the uniform qudit case

If σ=I/d, unitary diagonalization and positivity make the single-site norm depend only on nonnegative eigenvalues x_1,…,x_d. Write `M_r=(d^(−1) sum_j x_j^r)^(1/r)`. For every integer q≥2 the exact sharp retention for every tensor power is

\[
 s_{d,*}(2,q)=\inf_{x\ge0,\;x\;\mathrm{not\ constant}}
 \frac{M_2^q-M_1^q}{M_q^q-M_1^q}.\tag{C}
\]

This is attained as an infimum over the normalized compact section M2=1, with the usual continuous extension at the constant vector (the limit is `1/(q−1)`). Strict positivity away from constants plus a quadratic Taylor expansion at the constant vector implies s_{d,*}>0 for any fixed d,q. For q=2 it equals1. Thus this is a complete exact tensorization criterion at all d and integer q, not a hierarchy of solved fixed dimensions. For d=2 and real q≥2, §3 of `PROOF.md` already gives the corresponding exact criterion, with no integrality restriction.

For a general full-rank σ, the exact single-site test is the same ratio with weighted L2, Lq and `|Tr σX|` in place of M2,Mq,M1, where it suffices to take PSD X (by CP positivity reduction). The ratio infimum is strictly positive in every fixed finite dimension: normalize `||X||_{σ,2}=1` and use Cauchy–Schwarz `Tr σX≤1`, equality only for X=I. In a neighborhood of I, numerator `1-(Tr σX)^q` controls the squared weighted L2 distance of X from its scalar part because `||X||_{σ,2}²-(Tr σX)²=||X-(Tr σX)I||_{σ,2}²`. The denominator vanishes to at least second order in the same traceless perturbation: the function `Tr(σ^(1/(2q)) X σ^(1/(2q)))^q` is smooth near positive definite scalar I and its first derivative at mI is `q m^(q−1) Tr σ(·)`, zero in the traceless direction. Compactness away from I bounds the ratio from below. (If the denominator is nonpositive the corresponding test imposes no restriction. In fact it is nonnegative by Schatten Hölder against `σ^(1−1/q)`.)

## 3. Nontrivial hypercontractivity in every finite qudit dimension, all finite exponent pairs

This section is a sufficient estimate, not exact tensorization outside §1. It gives a uniform-in-number-of-sites result even for non-power-of-two local dimension. Let h(p,q)>0 be any of the **verified mathematical** qubit sufficient thresholds from `PROOF.md`: exact s_* for p≤2≤q, equation (5) for p≥2, equation (7) for p≤q≤2. These can be chosen tending to1 when q↓p with p>1 fixed. For crossing2 take the NW16 boundary near2, and for lower/upper ranges this follows directly from (6),(7). The standard limiting endpoints p=q are trivial.

Fix d≥2 and choose k with D=2^k≥d. Set m=floor(D/d), r=md/D∈(0,1]. Define a positive unital normalized-trace-preserving lift

\[
 L(A)=A^{\oplus m}\oplus\tau_d(A)I_{D-md}.
\]

(If the residual dimension is zero the last block is absent.) For products of this lift the normalized p norm cannot increase: expansion into direct-sum branches gives the weighted average of normalized partial-trace p moments over qudits in residual blocks, each partial trace is contractive, and each branch's identical copies are counted with total probability r. This proof works for all complex X and p≥1.

Treat D as k qubits per lifted site. Apply the qubit erasure inequality with retention t=h(p,q) independently to every one of the kn qubits. Postprocess its direct-sum flags and output algebra as follows. If all k qubits of a local block survive, read the orthogonal direct-sum label: for one of the m copies retain its d-dimensional component, otherwise erase this block. If at least one qubit was erased, erase the entire block by normalized trace of whatever remains; iterated normalized partial trace equals the original `τ_D` of the lift, namely τ_d. Under the output normalized tracial state, this postprocessing is contractive in weighted q norm: discard/coarsen flags by averaging and apply conditional traces; all complete-copy branches are identical, so merging them is isometric and their probabilities add. The resulting operator blocks are exactly the original qudit retained/erased conditional traces, with independent retention

\[
 s=r\,t^k.
\]

Hence the d-level erasure HC inequality holds for every n and every complex X whenever

\[
 s\le \frac{d\lfloor2^k/d\rfloor}{2^k}\,h(p,q)^k.\tag{D}
\]

Further erasure only decreases each fixed-q norm by conditional-trace contraction and mask coupling. For every d,p,q with 1<p≤q<∞, this gives some positive permitted retention. For every fixed d,p>1 and s<1, choose k sufficiently large that r>s; then for q>p sufficiently close to p, h(p,q) is sufficiently close to1, and (D) holds. Thus it also gives nontrivial hypercontractivity arbitrarily close to the identity, not just a high-noise regime. For d a power of two, r=1 and no padding loss is needed. This is a positive answer to the existence question for all uniform qudit dimensions and exponents; exact tensorization for general real q or p≠2 still does not follow.

## 4. Remaining questions

- Exact qudit tensorization here is for p=2 and integer q≥2. Extending it to real q→2 would touch exact tensorization of the qudit depolarizing log-Sobolev constant (the derivative at retention near1); the 2026 primary PODS paper obtains a 0.96-factor approximation, not the exact general case. No claim of solving that stronger problem.
- Weighted σ result treats rectangular non-fixed erasure expanding maps, not all channels or all reference states: ω is the specified sσ⊕(1−s), and exponents are as stated.
- Published integer norm compression and the 2026 PODS induction must be credited clearly; the new point is the exact flag/erasure term, entrywise trace comparison with potentially indefinite compression, and dimension-changing reference state. Focused source search found no statement covering this rectangular erasure case; comprehensive priority not certified.
- Full Lean formalization requires general Schatten Holder, positivity reduction, and triangle inequality, absent as named lemmas in the pinned Mathlib. Do not count this note as kernel-verified. The literal original Theorem 3.2 Case 1 counterexample already is kernel-verified.
