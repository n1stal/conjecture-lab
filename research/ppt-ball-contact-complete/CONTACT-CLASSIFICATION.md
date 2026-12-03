# Which ordinary PPT-entangled states come closest to white noise?

Jaime Nistal, with Codex assistance. Private manuscript for audit, 3 December 2026. Complex Hilbert spaces throughout. No absolute-PPT claim. No claim of independent scholarly peer review or unrestricted bibliographic priority.

## Statement

Put $D=mn$, where $m,n\ge 3$. Among ordinary PPT-entangled density matrices, the infimum of purity is $1/(D-1)$ and the infimum of Hilbert–Schmidt distance to $I/D$ is $1/\sqrt{D(D-1)}$. Neither is attained because the **closed** Gurvits–Barnum ball is separable. The states in their closure that attain these infima are exactly
$$\frac{I-|a\otimes b\rangle\langle a\otimes b|}{D-1},\qquad \|a\|=\|b\|=1.$$
The limit set is the same when both the state and its partial transpose are required to be positive definite at every step. “Closest” always refers to the closure. The formal statement allows arbitrary product factors with normalized tensor, an equivalent convention. This is a statement about geometry of entanglement, not distillation rates or device performance.

The distance bound and the explicit approaching family are proved in [the construction](PROOF-NOTES.md). Gurvits and Barnum proved the matching lower bound. The witness and seed PPT matrix used in the family come from Miller and Olkiewicz, not from this work. Below we explain why there are no other limiting orientations.

## 1. The limiting detector is necessarily pure or partially transposed pure

Normalize a Hermitian block-positive entanglement detector $W_j$ of an entangled state $X_j$ by $\operatorname{Tr}W_j=1$. Such detectors exist by separation of the actual closed separable cone. For an approaching sequence $X_j\to X_*$ with limiting purity $1/(D-1)$, the Gurvits–Barnum block-positive inequality $\operatorname{Tr} W_j^2\le1$ gives
$$
  \|W_j-[I-(D-1)X_j]\|_2^2
  < (D-1)^2(\operatorname{Tr}X_j^2-1/(D-1)).
$$
The strict inequality uses $\operatorname{Tr}(X_jW_j)<0$. Thus $W_*=I-(D-1)X_*$ is block-positive, has unit trace and satisfies $\operatorname{Tr}W_*^2=1$.

Here is an algebraic equality argument. Vanishing of the averaged two-sided compression deficits implies that every compression to a fixed local vector, on either side, is positive semidefinite with rank at most one. To see “every,” rotate the exact finite fourth-moment identity to a basis containing the specified vector. Diagonalize the Alice marginal and write the Bob-valued blocks $H_{ij}$ of $W_*$. For every $i$, $H_{ii}=u_i u_i^*$. Rank-one compression on Bob gives, for every $y$,
$$|y^* H_{ij} y|^2=|\langle u_i,y\rangle|^2|\langle u_j,y\rangle|^2.$$
Polarization shows that when either vector is zero, the block vanishes. Otherwise a vector in both kernels annihilates both arguments of $H_{ij}$ (apply this modulus identity to $y\pm r$ and $y\pm ir$). For independent $u_i,u_j$, in dual coordinates matching the two functionals the diagonal coefficients vanish, and the two off-diagonal coefficients $a,b$ satisfy $|az+b\bar z|=|z|$. Evaluation at $1,i,1+i$ forces one coefficient to vanish and the other to have modulus one. In the dependent nonzero case the modulus identity would force $H_{ij}$ to be a nonzero scalar times $u_i u_i^*$; this is impossible because its trace is zero in the chosen Alice basis. The same trace-zero condition now forces the surviving distinct $u_i,u_j$ to be orthogonal.

Consequently each nonzero block chooses a phase and one of the two orientations $u_i u_j^*$ or $u_j u_i^*$. Orthogonality lets one prescribe the full list of complex inner products with the nonzero $u_i$. All corresponding scalar block matrices are rank-one Gram matrices. The all-ones prescription makes the phases a single rank-one phase matrix. Prescribing one coordinate $i$ to be $\sqrt{-1}$ and all the others to be $1$ forces the orientations of edges incident to $i$ to agree, by the rank-one triple relations. The orientation is symmetric in the endpoints, hence the choice is global (one and two active indices are immediate). Undoing the local basis change yields
$$W_*=|q\rangle\langle q|\quad\text{or}\quad W_*=(|q\rangle\langle q|)^\Gamma,\qquad \|q\|=1.$$
The equality characterization was also discussed in the lab's earlier [Song–Chen work](https://github.com/n1stal/conjecture-lab); we make no independent priority claim for it here. This formal proof covers arbitrary rectangular local dimensions.

## 2. The complementary projector of an entangled vector has a separable neighborhood inside the PSD cone

Write $P_q=|q\rangle\langle q|$ and let $q$ be a unit, **nonproduct** vector. We prove that no sequence of positive semidefinite entangled operators can tend to $I-P_q$. The key point is that the hyperplane itself may move, including across changes of Schmidt rank.

Put $f_j(x)=\sum_i\overline{q_{ij}} x_i$. For fixed pivot $j$, use the polynomial product chart
$$w_j(q;x,y)=x\otimes(f_j(x)y-\textstyle\sum_b f_b(x)y_b\,e_j).$$
It is regular everywhere, including where $f_j(x)=0$, and orthogonal to $q$. We also use the corresponding chart after exchanging Alice and Bob.

**Spanning and polarization.** Because $q$ is not a product vector, there is a pivot $j$ and a column $b$ such that $f_j,f_b$ are independent: a nonzero two-by-two minor suffices. The span of $w_j(q;x,y)$, over all $x,y$, is exactly $q^\perp$. Indeed, if the linear forms $g_b$ of an annihilator obey $f_j g_k=f_k g_j$ for every $k$ on every $x$, then $g_j$ vanishes on $\ker f_j$: first check $x$ for which $f_b(x)\ne0$, and add a fixed $v\in\ker f_j$ with $f_b(v)\ne0$ for all remaining $x$. Thus $g_j=c f_j$, and $g_k=c f_k$ for all $k$ (first off the hyperplane, then on it by linearity). This computes the annihilator exactly.

Furthermore, if a Hermitian $H$ has zero expectation on every such chart vector, then every mixed matrix element between any two chart vectors vanishes. Join two chart points by an affine path in $(x,y)$ with complex parameter $z$. Its vector coordinates are polynomials in $z$. For a bivariate polynomial $F(s,t)$, the condition $F(\bar z,z)=0$ for all complex $z$ implies $F=0$: substitute $s=a-ib,t=a+ib$; first extend in $a$ from real to complex, then in $b$. Apply this to the polarized expectation polynomial. As a result, if $Hq=0$ and all chart expectations vanish, then $H=0$.

**Exact identity controlling positivity.** For unitary $U$ on Alice let $\mathcal A_U$ be the fourth-moment design consisting of $x=U\theta$ with each coordinate of $\theta$ independently uniform in $\{1,i,-1,-i\}$, together with each $x=Ue_i$ of weight one. This is a positive (not probability-normalized) measure with fourth tensor equal to the two pairings. Let
$$G_A(q)=\mathbb E_{\mathcal A_U}\sum_{j,k}|w_j(q;x,e_k)\rangle\langle w_j(q;x,e_k)|,$$
and define $G_B(q)$ similarly in reverse order, rotating Bob by any unitary. A direct fourth-moment computation, writing $\rho_A,\rho_B$ for the two partial traces of $P_q$, yields
$$G_A=2(I-P_q+\rho_A\otimes I-I\otimes\rho_B),\qquad
G_B=2(I-P_q-\rho_A\otimes I+I\otimes\rho_B).$$
Thus $G_A+G_B=4(I-P_q)$. If $H$ is nonnegative on the two chart families and $\operatorname{Tr}((I-P_q)H)\le0$, every summand in every such decomposition has zero expectation. Varying $U$ covers every Alice vector up to scale. For each fixed $j,x$ the positive form in $y$ has zero diagonal on a basis and is therefore identically zero. The preceding paragraph forces $H=0$ when $Hq=0$. The dimension formula for induced maximal faces of Chen–Đoković is related previous geometry; it is not assumed in this argument.

**Compactness with a moving kernel.** If PSD, nonseparable $X_j\to I-P_q$, let $s_j$ be a minimum eigenvalue and choose its normalized eigenvector $v_j$. We have $0\le s_j\le q^*X_jq\to0$. Passing to a subsequence, $v_j$ tends to a unit vector spanning $\mathbb Cq$. Write $Y_j=X_j-s_j I$, $R_j=I-|v_j\rangle\langle v_j|$. Let $W_j$ be trace-one block-positive detectors of $X_j$. Since $\operatorname{Tr}(Y_jW_j)<0$ and $Y_j=R_jY_jR_j$, the compression $R_jW_jR_j$ is nonzero. Divide it by any fixed matrix norm and take a convergent subsequence. The limit $H$ has norm one, kills $q$, and $\operatorname{Tr}((I-P_q)H)\le0$. Every chart $w_j(v_\ell;x,y)$ is an exact product vector in $v_\ell^\perp$; evaluating the compressed detectors there and passing to the limit gives nonnegativity for the two chart families. The design identity forces $H=0$, a contradiction. No continuity of a chosen Schmidt basis or constancy of Schmidt rank was used.

## 3. The contact locus

By §1, $X_*=(I-P_q)/(D-1)$ or $(I-P_q^\Gamma)/(D-1)$. If $q$ is entangled, §2 contradicts positivity and nonseparability along the approaching sequence in the first case. In the second apply §2 to its partial transposes, also positive and nonseparable. Partial transpose preserves both the separable cone and its complement as a set of Hermitian operators (in the complement it need not preserve positivity; here PPT supplies it). Thus $q$ must be a product vector. Partial transpose just conjugates one product factor and hence both forms give the same product-complement orbit.

Conversely the sparse $3\times3$ affine family, identity-padded in bigger local dimensions, approaches the standard $00$ complement while the state and PT are strictly positive. Local unitary conjugation carries this example to **every** normalized product-complement state. This proves the two directions. The trace-one identity $\|X-I/D\|_2^2=\operatorname{Tr}X^2-1/D$ gives the metric statement.

See [ExactContact.lean](ExactContact.lean), [MetricContact.lean](MetricContact.lean), [EntangledHole.lean](EntangledHole.lean), and the full [source order](Modules.txt). No mathematical claim here settles whether absolute PPT implies absolute separability. The general qubit–qudit case is not covered by the construction. External acquisition and source credit: [THIRD_PARTY.md](THIRD_PARTY.md); [Chen–Đoković 2015](https://arxiv.org/abs/1501.00745); [Gurvits–Barnum](https://arxiv.org/abs/quant-ph/0204159); [Miller–Olkiewicz](https://arxiv.org/abs/1412.7469); [Bandyopadhyay–Roychowdhury](https://arxiv.org/abs/quant-ph/0302043).
