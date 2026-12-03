# Exact biased one-letter erasure threshold and real-exponent qubit tensorization

Private mathematical checkpoint, 2026-12-03. Builds on independently audited `PROOF.md` and `QUDIT-WEIGHTED-TENSORIZATION.md`, and the one-spike lemma in `SCALAR-SHARP-ONE-SPIKE.md`. Statements here are not yet Lean-checked or comprehensively novelty-audited. We explicitly credit Araki–Lieb–Thirring, Birkhoff's theorem, King 2003, Watrous 2005, and the recent integer-compression proofs in Dong et al. arXiv:2606.17729v3.

## 1. Single-letter weighted erasure contraction is always classical

Let σ be any full-rank density matrix, eigenvalues λ_i>0. Define weighted norms and erasure expanding map as in the prior note: `||X||_{σ,p}=||σ^(1/(2p)) X σ^(1/(2p))||_p`, `Eσ X=X⊕TrσX`, output state `ω=sσ⊕(1−s)` with s∈(0,1). For arbitrary real `1≤p≤q<∞`, **the induced weighted p→q norm of Eσ is attained on a nonnegative diagonal matrix in an eigenbasis of σ**, and equals the classical p→q erasure norm of a probability space with atom weights λ_i. This holds also for p=1 or q=p, using the same proof.

Proof: reduce to PSD X via CP conjugation and Watrous's positive-input theorem. Normalize so `||X||_{σ,p}=1`, and put `ρ=(σ^(1/(2p))Xσ^(1/(2p)))^p`, a density matrix. Then

\[
 m=\operatorname{Tr}\sigma X=\operatorname{Tr}\sigma^{1-1/p}\rho^{1/p},\qquad
 \|X\|_{\sigma,q}^q=
 \operatorname{Tr}\left(\sigma^{(1/q-1/p)/2}\rho^{1/p}\sigma^{(1/q-1/p)/2}\right)^q.
\]

The Araki–Lieb–Thirring trace inequality, for PSD A,B and q≥1, says `Tr(B^(1/2) A B^(1/2))^q≤Tr(B^(q/2) A^q B^(q/2))`. Apply A=ρ^(1/p), B=σ^(1/q−1/p) (positive definite), to get

\[
 \|X\|_{\sigma,q}^q\le\operatorname{Tr}\sigma^{1-q/p}\rho^{q/p}.
\]

Let r_j be eigenvalues of ρ, and D_ij the squares of the absolute overlaps between the eigenvectors of σ and ρ. D is doubly stochastic. The two quantities `m` and the last trace bound are linear in D, so write Birkhoff's convex decomposition `D=∑_π θ_π P_π`. For each permutation π define the diagonal nonnegative classical vector

\[
 x_i^{\pi}=(r_{\pi(i)}/\lambda_i)^{1/p},\quad
 \sum_i\lambda_i(x_i^{\pi})^p=1,\quad
 m_\pi=\sum_i\lambda_i x_i^\pi,\quad
 Q_\pi=\sum_i\lambda_i(x_i^\pi)^q.
\]

Then `m=∑θ mπ` and the ALT upper bound is `∑θ Qπ`. Positivity and Jensen for t^q give

\[
 \|\mathcal E_\sigma X\|_{\omega,q}^q
 =s\|X\|_{\sigma,q}^q+(1-s)m^q
 \le \sum_\pi \theta_\pi\bigl(s Q_\pi+(1-s)m_\pi^q\bigr).
\]

The right side is at most the largest classical diagonal value for normalized weighted p norm. Conversely every nonnegative diagonal vector gives an actual matrix with identical weighted norm and mean, so the induced maxima agree exactly. This proof avoids requiring `σ` to commute with the original input X. It also shows no noncommuting one-letter obstruction exists at any finite exponents in this erasure model.

## 2. Classical biased atom extremizer: smallest atom suffices

Let λ_i>0, sum λ_i=1, and `μ=min_i λ_i` (dimension≥2). For `1<p<q<∞`, the exact single-letter threshold from §1 is

\[
 s_{\mu,*}(p,q)=\inf_{0\le u<1}
 \frac{[\mu+(1-\mu)u^p]^{q/p}-[\mu+(1-\mu)u]^q}
 {\mu+(1-\mu)u^q-[\mu+(1-\mu)u]^q}. \tag{F}
\]

In particular it depends only on the smallest eigenvalue, not the whole spectrum. We prove this by extending the moment-extremizer argument in `SCALAR-SHARP-ONE-SPIKE.md` to arbitrary weights. For a nonconstant nonnegative vector, fix first and pth weighted moments. Maximize qth weighted moment on the compact feasible set. At any optimizer with at least two distinct positive coordinates, Lagrange multipliers yield, after dividing the positive weights,

\[
 q x^{q-1}=\alpha+p\beta x^{p-1}.
\]

As before at most two positive values 0<a<b occur. The intercept α is strictly negative, the second variation at b strictly positive. There is at most one b-coordinate: for two b-coordinates of weights w1,w2 take variations +1/w1,−1/w2, tangent to both constraints, contradicting the strictly positive Lagrangian second variation. There are no zero coordinates: with one zero coordinate's weight w0, vary its value to t>0 and adjust one a and b via the invertible weighted constraint Jacobian; the first derivative of the q objective is `−α w0>0`.

If all positive entries equal c and at least two such entries exist along with a zero, use that zero of weight w0 and two c-coordinates of weights w1,w2. Set `W=w1+w2`, `m=c−w0 t/W`, and perturbed positives `m+w2 v/W, m−w1 v/W`. The weighted first moment is preserved after replacing zero by t. The pth-moment equation determines v→0, with

\[
 \frac{p(p-1)}2 c^{p-2}\frac{w_1w_2}{W}v^2
 =p c^{p-1}w_0t+o(t),
\]

because the weighted perturbation is centered and its variance coefficient is w1 w2/W. Existence follows as in the uniform proof: the p-moment as a function of v is strictly increasing for v>0 near 0; its target exceeds value at0 by `p c^(p−1)w0t+o(t)`. Consequently the qth moment strictly increases by `q c^(q−1) w0 (q−p)/(p−1) t+o(t)`. This contradicts maximality. Thus only the constant vector, a rank-one vector, or one b with all other entries equal a>0 can maximize.

Next show the high coordinate can be chosen with smallest weight. Fix a positive mean m and pth moment C>m^p. A two-value distribution with high probability w and values `0≤a<m<b` is feasible exactly when `C≤m^p w^(1−p)`; given w and C, b is determined uniquely by strict convexity (increasing b with a chosen to preserve mean). On the interval of w where inequality is strict, both a,b>0 and depend smoothly on w by the invertible two-moment Jacobian. Let Q(w)=w b^q+(1−w)a^q. Differentiate the two preserved moments and use the same α,β satisfying `q x^(q−1)=α+pβx^(p−1)` at x=a,b:

\[
 Q'(w)=b^q-a^q-\alpha(b-a)-\beta(b^p-a^p).
\]

This is `g(b)-g(a)` for `g(x)=x^q−αx−βx^p`. On a<x<b, `g'(x)<0`, because the graph of the strictly convex map `y↦q y^((q−1)/(p−1))` lies strictly below its chord between `y=a^(p−1),b^(p−1)`. Therefore Q'(w)<0. The maximal feasible w endpoint may have a=0, and continuity gives the same strict improvement when replacing that w by any smaller positive weight. For any feasible w≥μ, the smaller weight μ remains feasible. Thus the maximal q moment for fixed first and pth moments is attained with one largest coordinate of weight μ and common smaller value elsewhere. This includes rank-one endpoints. Applying homogeneity and minimizing the erasure ratio yields (F).

The q=p endpoint is trivial threshold1, p=1<q only s=0, and dimension1 is trivial. For p>1 the ratio at u→1 converges to `(p−1)/(q−1)` by second-order expansion, so the canonical compactified formula has strictly positive minimum. When μ<1/2 (in particular d≥3), correlation-bound equality is always insufficient for any p<q: use two values with mean-zero perturbations h_high=1−μ, h_low=−μ and weights μ,1−μ. Its third moment `μ(1−μ)(1−2μ)>0`; raised inequality's cubic coefficient at the correlation boundary is `q(p−1)(q−p) E h^3/6>0`, as in the uniform qudit note.

## 3. Exact real-exponent weighted qubit tensorization

For a heterogeneous list of qubits with arbitrary full-rank σ_i and retention s_i, **the induced weighted p→q norm of their product erasure map is exactly the product of single-site norms for all real `1≤p≤2≤q<∞`**, not just p=2 integer q. This generalizes the audited uniform qubit correction and integer biased qudit result.

Proof: repeat the induction in `QUDIT-WEIGHTED-TENSORIZATION.md` §1 with b_ij=`||X_ij||_{Σ',p}` instead of input2. At the retained q-weighted block, King's positive 2×2 norm compression applies for q≥2 to give upper bound by the actual Schatten q norm of `σ^(1/(2q)) [a_ij] σ^(1/(2q))`. Both a=[a_ij] and b=[b_ij] are PSD real symmetric entrywise nonnegative by the 2×2 block positivity/Hölder condition; after identical positive diagonal scaling this is still true. The induction gives entrywise a≤K b, and the source-corrected 2×2 monotonicity argument (increase diagonals in Löwner order, then offdiag via eigenvalue majorization) holds for any q≥1. The erased scalar bound via triangle is the same. Apply single-site induced p→q bound to b. Finally King's reverse norm compression for 1≤p≤2 applied to the weighted input PSD matrix gives `||b||_{σ,p}≤||X||_{σ⊗Σ',p}`. Thus the product bound follows. The tensor product lower bound and CP reduction are unchanged.

By §1–2 the **exact sharp retention threshold for every positive tensor power of a biased qubit** in that full cross-2 exponent range is now (F) with μ=λ_min(σ); and for arbitrary-dimensional biased qudits the same (F) is exact at p=2 and every integer q≥2 by the prior audited theorem. This remains partial relative to the much broader source requests outside those exponent/channel ranges. For uniform μ=1/2 the NW16 binary restriction and quartic counterexample are recovered.

## 4. Further possible genuinely uniform biased HC in all real exponent ranges

This is a rigorous route using published generalized depolarizing estimates; do not claim an optimal parameter region. Write Ψ for the adjoint of `Eσ: L_2(σ)→L_2(ω)` with weighted Hilbert norms. For output blocks `Y=[[A,C],[D,b]]`, direct calculation gives `Ψ(Y)=s A+(1−s)b I` (cross-flag blocks annihilated). Locally

\[
 E_\sigma^*E_\sigma=\Delta_{s,\sigma},\qquad
 0\preceq E_\sigma E_\sigma^*\preceq\Delta_{s,\omega}
\]

as positive operators on weighted Hilbert space; here `Δ_{s,σ}(X)=sX+(1−s)TrσX I`. The second identity/inequality follows by splitting output into identity, retained block traceless relative to σ (eigenvalue s), flag contrast and cross-flag subspaces (eigenvalue 0). Tensoring preserves positive-operator order. Thus

\[
 \|E_\sigma^{\otimes n}X\|_{\omega^{\otimes n},2}
 =\|\Delta_{\sqrt{s},\sigma}^{\otimes n}X\|_{\sigma^{\otimes n},2},\qquad
 \|\Psi^{\otimes n}Y\|_{\sigma^{\otimes n},2}
 \le\|\Delta_{\sqrt{s},\omega}^{\otimes n}Y\|_{\omega^{\otimes n},2}.
\]

The weighted dualities are exact under pairing `Tr X* σ^(1/2) Y σ^(1/2)`; conjugate exponents use the standard weighted norm. Published dimension-uniform-in-n depolarizing HC estimates (e.g. Dong et al. arXiv:2606.17729v3 Theorem1.1, with dimension/state-dependent single-site constants) therefore convert to nontrivial weighted erasure p→2 and 2→q estimates respectively. For each fixed s<1,σ, the depolarizing time bounds admit p<2 and q>2 sufficiently close to 2 because required times tend to0 at equal exponents; by weighted complex interpolation with Eσ's L1→L1 and L∞→L∞ contractions, each fixed p∈(1,∞) has some q>p. For all target finite p<q, the strong-noise region can be handled using p→2 depolarizing and the earlier integer 2→ceil(q) exact threshold, splitting erasures as described below, plus interpolation for p≥2. This uses nontrivial published depolarizing HC as prior, rather than relying on the qubit lift. Detailed optimization and full real-exponent sharpness remain open.

To see the splitting, apply two successive expanding erasures with state update `σ→ω_1=s_1σ⊕(1−s_1)→ω_2=s_2ω_1⊕(1−s_2)`. Each local output is `X⊕m⊕m`, so merging its two equal scalar flag blocks is an isometry of weighted output norms on this range; their combined probability is `1−s_1s_2`. Tensor products preserve this exactly. Consequently composing any p→2 bound for first stage with 2→q for second stage gives weighted erasure bound at retention s=s_1s_2, arbitrary n. The reference state ω_1 is fixed once s_1 is chosen and full rank. For p>2, take integer k≥2q/p, use exact (2,k) contraction at some positive retention supplied by (F), then weighted interpolation with ∞→∞ at θ=2/p yields (p,pk/2) contraction; reducing q by weighted monotonicity completes all finite q≥p. Interpolation between (1,1) and a nontrivial (p0,2) handles any p<q≤2 for sufficiently small retention (choose p0 sufficiently close to p or below p as needed). The endpoint weighted L1 contraction follows from positivity+state-preservation of the conjugated map, and ∞ contraction from unital CP. These observations answer existence of genuinely nontrivial uniform-in-n biased erasure HC across all local dimensions and all finite 1<p<q, without solving exact optimum outside the tensorization ranges of §3.
