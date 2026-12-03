# Sharp cross-2 quantum erasure hypercontractivity: a correction and an extension

Private mathematical work, 2026-12-03. Candidate by Jaime Nistal's AI-assisted research project. This note does not claim external confirmation, novelty priority, or a proof of the entire quantum hypercontractive region. Main correction and extension below are mathematical proofs using explicitly credited published norm-compression and positivity results. The exact one-qubit counterexample is being separately kernel-checked.

## 1. Original statement and exact contradiction

Z. Bao, Y. Dong, F. Ou, P. Yao, *Hypercontractivity for Quantum Erasure Channels via Variable Multipartite Log-Sobolev Inequality*, IEEE Trans. Inf. Theory 71(7), 5400–5417 (2025), DOI [10.1109/TIT.2025.3566485](https://doi.org/10.1109/TIT.2025.3566485), [arXiv:2311.14321v2](https://arxiv.org/html/2311.14321v2), Theorems 1.2 and 3.2 Case 1, Eq. (10), states with `c=1` that the following inequality holds for all `1≤p≤2≤q` and all retention probabilities `s=1−ε≤(p−1)/(q−1)`:

\[
 \left(\sum_{S\subseteq[n]} s^{n-|S|}(1-s)^{|S|}\|\tau_S X\|_{q,\mathrm{norm}}^q\right)^{1/q}\le \|X\|_{p,\mathrm{norm}},\qquad
 \tau_S X=2^{-|S|}\operatorname{Tr}_S X. \tag{HC}
\]

The CWI institutional author's PDF, dated January 21, 2026, includes the exact same formula and parameter domain: [PDF](https://ir.cwi.nl/pub/35176/35176.pdf), [bibliographic record](https://ir.cwi.nl/pub/35176/). No reliance on an equation parser or on a changed Schatten normalization. The arXiv revision history listed v2 (April 30, 2025) as current at the check on December 3, 2026. We have verified these author versions, not the paywalled IEEE typeset edition itself.

Set `n=1,p=2,q=8,ε=6/7`, and take the actual positive semidefinite two-by-two matrix `X=diag(1,0)`. Write `τ=Tr/2`. The empty erased set leaves `X`, with `τ(X^8)=1/2`; the fully erased set leaves the scalar `τ(X)=1/2`. Thus the two sides of (HC), raised to the eighth power, are respectively

\[
 \frac17\frac12+\frac67\left(\frac12\right)^8=\frac{67}{896},
 \qquad \left(\tau X^2\right)^4=\frac1{16}=\frac{56}{896}.
\]

The hypothesis is met exactly: `1−ε=1/7=(p−1)/(q−1)`. The gap is `11/896>0`. Tensor powers of this witness have eighth-power quantities `(67/896)^n>(56/896)^n` for every positive n, because both sides of (HC) multiply over product matrices. The counterexample is classical diagonal, not a phenomenon requiring quantum correlations or a numerical approximation.

More generally, for fixed `p>1` and `q>p`, the same rank-one witness requires

\[
 s\le \frac{2^{q(1-1/p)}-1}{2^{q-1}-1}.\tag{1}
\]

As `q→∞` with `p` fixed, the right-hand side is asymptotic to `2^(1−q/p)`. Consequently **no fixed finite exponent** `c` in the proposed general form `s≤((p−1)/(q−1))^c` can yield (HC) over arbitrarily large q, even on one diagonal qubit. This does not impugn the paper's separate `1≤p≤q≤2,c=2` assertion.

## 2. Entire corrected correlation-bound domain in the cross-2 range

The first step in the source Appendix D, Lemma D.3, invokes Chandra Nair and Yan Nan Wang, *Evaluating hypercontractivity parameters using information measures*, ISIT 2016, 570–574, [author's primary PDF](https://chandra.ie.cuhk.edu.hk/pub/papers/HC/BEC.pdf). Its Theorem 3 specifically concerns classical uniform binary input and erasure output, using Hölder-conjugate parameters `λ₁,λ₂`. At the correlation boundary `(λ₁−1)(λ₂−1)=1−ε`, hypercontractivity holds **if and only if** `ε−1/2≤(3/2)(λ₂−1)`. Our parameters are `λ₁=p` and `λ₂=q/(q−1)`. Evaluating this inequality at `s=(p−1)/(q−1)` gives exactly

\[
 q\le 2p+2.\tag{2}
\]

Thus the original invocation of the classical base case omits a necessary restriction. If `1<p≤2≤q≤2p+2`, the original retention criterion is valid for one qubit; if `q>2p+2`, it is false at the claimed boundary. Lowering s improves (HC) for each fixed p,q: each extra conditional trace is a contraction in normalized Schatten q-norm, and the random masks can be coupled by additional independent erasures.

There is also a local, self-contained proof of the necessity of (2). On a single qubit use eigenvalues `1+u,1−u` for small positive u. Expand both sides of (HC) to the qth power at the correlation boundary. The constant and quadratic coefficients cancel, and the left-minus-right quartic coefficient is exactly

\[
 \frac{q(p-1)(q-p)(q-2p-2)}{24}.
\]

Indeed with `F_r(u)=((1+u)^r+(1-u)^r)/2`, the difference is `1+s(F_q(u)−1)−F_p(u)^(q/p)`; insert the binomial coefficients through degree four. Therefore for every `q>2p+2` and `p>1`, a sufficiently small positive u violates the asserted bound. The quartic proof is independent of NW16's sufficiency result.

## 3. Exact sharp replacement, all p≤2≤q and all tensor powers

For `1≤p≤2≤q<∞`, define the scalar threshold

\[
 s_*(p,q)=\inf_{0\le x<1}\frac{((1+x^p)/2)^{q/p}-((1+x)/2)^q}{(1+x^q)/2-((1+x)/2)^q}.\tag{3}
\]

The denominator is positive (strict convexity of `t^q`), the numerator nonnegative (power mean monotonicity); the limiting value at `x→1` is `(p−1)/(q−1)`. The expression extends there continuously, so the infimum is finite. For `p>1` it is strictly positive by continuity and strict power mean comparison; for `p=1` it is zero, and `p=q=2` gives one.

**Theorem.** For every `1≤p≤2≤q<∞` and `s∈[0,1]`, (HC) holds for every n and every complex matrix X **if and only if** `s≤s_*(p,q)`. In fact for every positive integer n, the universal all-X inequality holds if and only if this same condition holds. Combined with NW16, the uncorrected boundary `s=(p−1)/(q−1)` is sharp and valid precisely in the cross-2 regime (2) (with `p=1` treated trivially).

Necessity at n=1 is immediate from positive diagonal eigenvalues `1,x`: the inequality raised to q is affine in s, and solving it gives (3). If the n=1 inequality fails, the tensor power of that single-site matrix fails at every positive n.

For sufficiency we make the existing Bao–Dong–Ou–Yao Appendix D induction explicit with its *actual* single-site condition. The proof uses King's published positive 2×2 block norm-compression theorem (*Inequalities for Trace Norms of 2×2 Block Matrices*, CMP 242, 531–545, 2003) and the positive-input reduction for completely positive induced Schatten norms (Watrous 2005, as also stated in source Lemma 3.1). We do not claim the norm-compression induction itself as new.

Use the finite direct-sum output map

\[
 \Phi_{s,q}(A)=s^{1/q}A\oplus(2(1-s))^{1/q}\operatorname{Tr}(A)/2.
\]

It is completely positive into the block-diagonal subalgebra of `M_3`. Its n-fold tensor product has unnormalized Schatten q-norm equal to `2^(n/q)` times the left side of (HC): each erased coordinate has factor `2(1−s)` in the qth power, and each retained dimension's ordinary trace is `2^(n−|S|)` times normalized trace. Hence (HC) is equivalent to

\[
 \|\Phi_{s,q}^{\otimes n}(X)\|_q\le 2^{n(1/q-1/p)}\|X\|_p.\tag{4}
\]

For a completely positive map the induced p→q norm is achieved on PSD inputs (for `p,q≥1` we can also prove the reduction directly using the PSD block `[[|X*|,X],[X*,|X|]]`, its image under `id_2⊗Φ`, block factorization and Schatten Hölder). Thus it suffices to prove (4) for PSD X.

With `n>1`, write `X=[[A,B],[B*,C]]` in the first-qubit block form. Let `Y_ij=Φ_{s,q}^{⊗(n−1)}(X_ij)`. This block matrix Y is PSD by complete positivity. Its entrywise q-norm compression

\[
 M_q(Y)=\begin{pmatrix}\|Y_{11}\|_q&\|Y_{12}\|_q\\\|Y_{12}\|_q&\|Y_{22}\|_q\end{pmatrix}
\]

is a PSD real matrix with nonnegative entries. King's theorem upper bounds `||Y||_q` by `||M_q(Y)||_q` because `q≥2`. Triangle inequality for the erased block gives `||(Y_11+Y_22)/2||_q≤(||Y_11||_q+||Y_22||_q)/2`. Thus the q-norm of the full output is at most `||Φ_{s,q}(M_q(Y))||_q`.

Let `K=2^((n−1)(1/q−1/p))`. The induction hypothesis for all matrices (including non-Hermitian B) gives the entrywise bound `M_q(Y)≤K M_p(X)`. Both compressed matrices are PSD and entrywise nonnegative, by King's theorem or the block factorization/Hölder inequality. For two such 2×2 matrices, entrywise order implies order of every Schatten q-norm for q≥1: first increase diagonals (Löwner order), then increase the nonnegative offdiagonal entries with fixed diagonals (fixed trace, smaller determinant, hence majorization of eigenvalues). The erased scalar also increases. Therefore

\[
 \|\Phi_{s,q}(M_q(Y))\|_q\le K\|\Phi_{s,q}(M_p(X))\|_q
 \le K\,2^{1/q-1/p}\|M_p(X)\|_p
 \le 2^{n(1/q-1/p)}\|X\|_p.
\]

The middle step is the exact one-site inequality from (3), and the last step uses King's reverse-direction norm compression for `1≤p≤2`. This proves the induction. The n=1 base PSD case covers all eigenvectors by unitary invariance. For clarity, positivity extends the n-site result to all complex matrices at each induction step, not just at the end.

**Scope note.** The source's Lemma D.2 is stated with real PSD matrices satisfying mere entrywise order; without nonnegative entries its assertion is not true (compare offdiagonal entries −a and 0 at equal positive diagonals). All matrices used in this induction are norm-compressions and are entrywise nonnegative, so the narrowed lemma above suffices. This is not a second gap in the actual induction.

## 4. Nontrivial whole range p>2 (source Remark 1.7)

The same paper explicitly leaves the range `q>p>2` open. A dimension-independent, nontrivial extension follows from the corrected cross-2 region via a positive power argument.

**Theorem.** For all `2≤p≤q<∞`, (HC) holds for every n and every complex matrix whenever

\[
 s\le s_*(2,2q/p).\tag{5}
\]

In particular, if `2≤p≤q≤3p`, a simple sufficient condition is

\[
 s\le \frac{p}{2q-p}.\tag{6}
\]

Unlike the monotone-norm inheritance of the p=2 bound at fixed q, (6) allows s→1 as q→p for **every** p≥2. For each fixed positive retention s<1 there is a genuine q>p region (all q sufficiently close to p), and for each finite p≤q the right side of (5) is positive. This is a sufficient bound, **not** a characterization of the sharp region for p>2.

Proof: For PSD X put `a=p/2≥1`. For each erased set S, let `E_S` be the trace-preserving conditional expectation onto the retained algebra, replacing erased coordinates by identity, so its normalized trace moments agree with `τ_S` moments. In an eigenbasis of `E_S X`, with unit eigenvectors v, we have

\[
 (\langle v,E_S Xv\rangle)^a \le \langle v,E_S(X^a)v\rangle,
\]

by scalar Jensen applied to the positive normalized functional `Z↦⟨v,E_S Z v⟩`. Raising to `q/a≥1` and summing, scalar Jensen again bounds the diagonal q/a moment by the actual normalized q/a trace moment. Hence

\[
 \tau (E_S X)^q\le \tau (E_S(X^a))^{q/a}.
\]

Weighted summation over S and the established sharp `(2,q/a)` theorem in §3 give

\[
 \sum_S w_S\tau (E_S X)^q
 \le \|X^a\|_{2,\mathrm{norm}}^{q/a}=\|X\|_{p,\mathrm{norm}}^q.
\]

Complete positivity again extends to all matrices. When `q≤3p`, the auxiliary output exponent `2q/p≤6=2⋅2+2`; §2 says sharp retention in the auxiliary cross-2 theorem is `1/(2q/p−1)`, proving (6).

An equivalent proof uses weighted tracial complex interpolation of the fixed map `X↦⊕_S τ_S X` between `L_2→L_{2q/p}` and `L_∞→L_∞`. The positive power proof above avoids needing that theorem.

## 5. Another sufficient bound below 2: interpolation, not claimed sharp

For `1<p≤q≤2`, write the fixed unscaled output map on the finite direct sum of kept-system algebras, with tracial state `⊕_S w_S τ_{S^c}`. It is unital and trace-preserving; it contracts L1→L1. Section 3 at `q_0=2` supplies exact contraction `L_{1+s}→L_2`. Standard finite-dimensional tracial Lp complex interpolation gives contractivity at reciprocals interpolated between these two pairs. For fixed `s∈(0,1)`, this means (HC) holds whenever

\[
 \frac1p\le 1-2\left(1-\frac1q\right)\frac{s}{1+s},\quad 1<p≤q≤2,
\]

or equivalently

\[
 s\le \frac{q(p-1)}{q(p+1)-2p}.\tag{7}
\]

For `x=(p−1)/(q−1)∈[0,1]`, the new condition is `s≤x q/(2−x(2−q))`, which is at least `x²` and at most x, with strict improvement when `1<p<q≤2`. It follows from `q≥2x−x²(2−q)`, since the latter right side increases to q at x=1. This improves the source's c=2 sufficiency in the entire lower-exponent range but does not establish the conjectural optimal c=1 there. Endpoints p=1,s=0 and s=1,p=q follow directly.

## 6. What this does and does not settle

- Complete exact correction of the claimed cross-2 region, as an explicit scalar variational criterion. The correlation-bound criterion has precisely the restriction (2), credited to NW16; quantum tensorization follows by the source's own Appendix D induction after correcting its base. No novelty claim for King's inequality or NW16 theorem.
- Genuine uniform extension to all finite `q≥p≥2` with explicit sufficient (5), answering the existence-of-hypercontractivity portion of Remark 1.7. Sharpness outside the crossing-2 range remains open; (5),(7) may not be optimal.
- The 2026 primary paper by S. Kundu and O. Lalonde, [arXiv:2609.05122v1](https://arxiv.org/abs/2609.05122), Theorem 32, reproduces the cross-2 assertion. This is evidence the omitted classical restriction propagated. No claim against its applications without checking their exact chosen exponent ranges. Focused source/erratum search as of Dec3 found no correction; exhaustive priority remains unverified. No outreach here.
- Source Theorems 1.8, 4.2 and Theorem 5.4 rely on separate lower-exponent estimates; the counterexample alone does not invalidate them. In particular the source's common-randomness factor-two problem is not solved by the elementary correction, though (7) improves certain estimates.
- Formal verification presently only targets the exact diagonal-matrix counterexample. The mathematical theorem (3) and extension (5),(7) cite standard external mathematical results and should not be described as all n Lean-checked unless independently formalized.
