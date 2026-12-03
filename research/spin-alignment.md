# Spin alignment: living research log

**Updated 3 December 2026. Status: open.** This is a set of working mathematical arguments and obstacles, not a solution of the conjecture. No original-priority claim is made for the partial arguments below. They have not yet been independently peer-reviewed or formally verified in Lean.

## Exact target

[Leditzky, Leung, Siddhu, Smith and Smolin, *The Platypus of the Quantum Channel Zoo*, §6.4, equations (95)–(96)](https://arxiv.org/abs/2202.08380) asks for the minimum von Neumann entropy of a mixture of independently chosen states on retained spins, with the same fixed noise state on the remaining spins. In the original qubit case $Q=\operatorname{diag}(1-s,s)$, $0\le s\le 1/2$. We investigate that entropy question, including its finite-dimensional qudit generalization.

Let $Q$ be a density matrix on $\mathbb C^d$, $P_0$ a rank-one projector onto a maximal-eigenvalue eigenvector of $Q$, and $\mu_I\ge0$, $\sum_{I\subseteq[n]}\mu_I=1$. Put
```math
H=\sum_{I\subseteq[n]}\mu_I |\psi_I\rangle\langle\psi_I|\otimes Q^{\otimes I^c},\qquad
H_0=\sum_{I\subseteq[n]}\mu_I P_0^{\otimes I}\otimes Q^{\otimes I^c},
```
where all $\psi_I$ are arbitrary unit vectors on their respective retained factors. Tensor factors are placed in their designated sites. There is no common-state compatibility assumption. The target is $S(H)\ge S(H_0)$, where $S(X)=-\operatorname{Tr}(X\log X)$. By concavity it suffices to consider pure retained states.

Literature boundaries:
- [Alhejji and Knill (2024)](https://arxiv.org/abs/2307.06894) prove the integer Schatten-power comparisons, classical case, and certain two-term cases.
- [Alhejji, *Refining Ky Fan's majorization relation*](https://arxiv.org/abs/2410.18254) resolves the two-letter case.
- [Song and Chen (2026)](https://arxiv.org/abs/2603.25410) disprove the stronger spectral-majorization conjecture. That is not a disproof of the original entropy inequality. [Alhejji–Kelson-Packer (2026)](https://arxiv.org/abs/2607.07913) exhibit failure of majorization even for product-retained examples.
- The compatible-marginals version is a different restriction, not part of the original hypothesis. Our target remains the unrestricted original entropy comparison. No proof of this full comparison was found in the literature search.

## Working partial arguments

We seek the sufficient, weaker-than-majorization comparison
```math
\det(tI+H)\ge\det(tI+H_0)\qquad(t>0).
```
Its implication for entropy follows by integrating $\log(1+x/t)$ from zero to a large cutoff and cancelling the common trace terms.

**1. All fully separable retained states.** This also allows different noise states at different sites. At a site (A), write the erased contributions as (Q\otimes B), the retained contributions as (K=\sum_i|a_i\rangle\langle a_i|\otimes B_i), with all (B_i\succeq0). Put (C=tI+Q\otimes B), (D=tI+\lambda_{\max}(Q)B), so (C\preceq I\otimes D). The determinant identity and inverse order give
```math
\det(C+K)\ge\det C\,\det(I+K'),\qquad
K'=(I\otimes D^{-1/2})K(I\otimes D^{-1/2}).
```
The Gram matrix of $K'$ is obtained from the Gram matrix of $\operatorname{Tr}_A K'$ (with zero padding) by a correlation Schur multiplier, from inner products of the vectors $a_i$. This is a unital trace-preserving positive map, so concavity of $\log(1+x)$ gives
```math
\det(I+K')\ge\det(I+\operatorname{Tr}_A K').
```
Factoring the aligned determinant in an eigenbasis of $Q$ identifies the right side with the determinant after aligning site $A$. Iterate. The same local step holds whenever $K'\preceq I_A\otimes\operatorname{Tr}_A K'$ (reduction criterion), by operator Jensen: set $B'=\operatorname{Tr}_A K'$, normalize $L=(I\otimes B'^{-1/2})K'(I\otimes B'^{-1/2})$ on the support; $0\preceq L\preceq I$, $\operatorname{Tr}_A L=I$. Apply Jensen for $\log(1+x)$ to the contraction $L^{1/2}$. General entanglement need not satisfy this criterion.

**2. At most three entangled retained contributions per site.** First align the product contributions at a site. More explicitly, let $C$ include erased and product-retained terms, and let $K_E$ comprise the genuinely entangled retained terms. Then $C\preceq I\otimes D$, with $D=tI+\lambda_{\max}(Q)B+\sum_{i\in P}B_i$, and item 1 bounds $\det C$ by its aligned analogue. After whitening the remaining $m$ entangled contributions by $D^{-1/2}$, their Gram determinant is $\det(I+\mathcal L(X))$, where $\mathcal L$ is a fixed positive linear map. Here $X\succeq0$ is the Gram of all site-coordinate components in the direct sum of the retained-rest spaces, with $m$ fixed diagonal-block traces. The concave log determinant attains its minimum on this compact convex set at an extreme point. If that point has rank $r$, support-preserving Hermitian perturbations give $r^2\le m$. Thus $m\le3$ forces rank one, permitting the common aligned site factor. For each branch, restrict its feasible retained-rest space to preserve any other site where its original state factors, so the replacement does not create new potentially entangled sites. Iteration establishes the log-determinant comparison whenever each site occurs in at most three potentially entangled retained branches (singleton branches can be arbitrarily numerous since they are product). In particular this covers all instances on at most three sites, in arbitrary local dimension. The argument is not a general rank-one extreme-point result for four or more branches.

**3. Commuting summands.** For any spectral threshold ranges of the individual summands, their joint span dimension is at least that of the corresponding aligned ranges. Indeed, in the ordered eigenbasis of $Q$, noise threshold spaces are spanned by downward-closed sets of basis indices. Generic common upper-triangular local changes of basis preserve those spaces and make every retained vector's all-zero coefficient nonzero. The local diagonal degeneration $e_a\mapsto u^a e_a$, $u\downarrow0$, preserves noise ranges and limits the retained vectors projectively to aligned vectors. Lower semicontinuity of rank proves the assertion. For commuting summands one may independently randomize spectral thresholds so that the product of complementary threshold projections has expectation $e^{-sH}$. Its trace is the common-kernel dimension, bounded above by the aligned counterpart. Consequently $\operatorname{Tr}e^{-sH}\le\operatorname{Tr}e^{-sH_0}$ for $s>0$, and integration gives entropy and shifted log determinant. The step about products of projections is specific to commuting summands.

## Exact obstructions to tempting shortcuts

- **Word domination does not imply entropy alignment for general matrices.** For $m\ge3$, take rank-$d$ commuting projections, $d\ge m-1$. In one family all share a common line, and all remaining directions are private. In a second family each pair has its own common line, no line shared by three, with private directions added to equalize ranks. Pad ambient dimensions to agree. Every product involving distinct labels in the second family has singular values dominated by the corresponding first-family product. Yet the unnormalized $\operatorname{Tr}X\log X$ of the sums is respectively $m\log m$ and $m(m-1)\log2$, in the opposite order to the desired implication. Actual spin cylinders have additional tensor constraints; this is not an original spin counterexample.
- **Local channel entropy order fails with ancillary systems.** The original problem is equivalent to a tensor-power channel comparison. The isometry maps the erased input $e$ to $\sum_a\sqrt{q_a}|a\rangle_Y|a\rangle_E$, and a retained $x$ to $x_Y|R\rangle_E$. Let $\Lambda$ be its environment channel and $\Phi$ measure its output and merge labels $R,0$. The target is $S(\Lambda^{\otimes n}\rho)\ge S((\Phi\Lambda)^{\otimes n}\rho)$. However complete one-site entropy order is false: for uniform qubit $Q$, take the pure superposition of equal-weight maximally entangled retained-qubit/ancilla and erased input with ancilla in |0⟩. The two output entropies with the ancillary identity are $\log2$ and $S(1/2,1/4,1/4)$, respectively. Thus simple tensorization of a complete one-site inequality is unavailable.
- The general arbitrary-positive-base Gram rank-removal shortcut is also false for four or more blocks in abstract settings. A proof of the spin inequality must use the extra tensor structure, rather than assume rank-one minimizers from concavity alone.
- Local small-perturbation positivity and numerical spectra cannot establish the full global inequality. The stronger majorization comparison is already false in the literature.

## Active approach: exterior powers and counting statistics

For uniform $Q=I/d$, index each branch $i$ by its retained set, let $V_i$ insert its unit retained vector into the physical tensor space, and put $w_i=\mu_i/d^{|I_i^c|}$. The column Gram determinant yields a branch-symmetric exterior-power operator whose expectation in the corresponding tensor powers of the retained vectors is exactly $\det(I+tH)$. For $W=\sum_i w_i>0$, the column variable space identifies with physical space tensor a branch-label space. Its Gram operator before specialization is $W P$, where $P=I_{\mathrm{phys}}\otimes|v\rangle\langle v|$, $v_i=\sqrt{w_i/W}$.

This allows a fermionic counting interpretation: occupation of the subspace $P$ in the Slater state is Poisson-binomial, with success parameters the eigenvalues of $H/W$. In the aligned state these instead are the sums $\sum_{i:\,y\text{ agrees with aligned retained factors of }i}w_i/W$ for each basis row $y$. Their probability generating functions are $\det(I+(z-1)H/W)$ and the aligned analogue. They have equal total mass and mean. A sufficient stronger goal is convex order of these counting distributions; equivalently the coefficients of the difference of the generating functions divided by $(z-1)^2$ are all nonnegative. This formulation is exact, but the inequality is conjectural.

We are investigating a still stronger positive-definite color-covariance determinant comparison:
```math
\det([M_{ij}V_i^* V_j]_{ij})\ge \prod_y\det M_{S_y},
\qquad S_y=\{i:y\text{ agrees with the aligned factors of }i\},
```
where $M$ is an arbitrary positive definite branch-label matrix. The rank-one update $M=I+t\sqrt w\sqrt w^{\,*}$ specializes to the shifted determinant goal. This is a proposed inequality, not a theorem. Exploratory finite operator and numerical checks have not resolved it. All-scale positivity of the resulting branch-symmetric exterior operator is the current bottleneck. A proof for uniform qubit noise would also handle the arbitrary qubit spectrum by expanding $Q=q_{\min}I+(q_{\max}-q_{\min})P_0$; repeated retained subsets can be treated as mixed states using concavity of log determinant. General qudit spectra need further work.

**Verification status.** Arguments in the first three items above are mathematical working proofs, not Lean-certified results. The counting-statistics and covariance reformulations are exact identities; their proposed inequalities remain unproved. There is no claimed resolution of the full entropy conjecture.

---

## Spin alignment: aligned states are strict local entropy minimizers

**Working note, 3 December 2026.** This is a local theorem about the original entropy question, not a proof of the global conjecture. The argument below has not been independently reviewed or checked in Lean. No priority claim is made.

In [Leditzky et al., §6.4](https://arxiv.org/abs/2202.08380), a branch retains a subset of spins and replaces the other sites with fixed noise. Fix finite-dimensional sites, independent site noise densities $Q_s$, and any fixed probability distribution on retained sets $I$. Let $H$ be the resulting mixture when each branch can independently choose any pure vector on its retained sites, and let $H_0$ be the aligned mixture that always chooses a product of top noise eigenvectors.

**What the local result says.** A counterexample for these fixed data cannot approach the aligned states arbitrarily closely. The only flat directions near alignment are exact symmetries:

- Group sites that are retained or erased together in every positive-probability branch into *atoms*.
- In an atom that is sometimes erased, all branches retaining it may jointly use the same arbitrary ray in the top eigenspace of its product noise. In an always-retained atom, they may use any shared ray.
- Take their tensor products in each branch. Call this orbit of aligned choices $O$.

For some $c,r>0$ depending on the fixed data, if the tuple of retained rays $P$ has product Fubini–Study distance less than $r$ from $O$, then
$$
S(H)-S(H_0)\ \ge\ c\,\operatorname{dist}(P,O)^2.
$$
This allows singular noise and singular $H_0$. Neither $c$ nor $r$ is claimed uniform in the number of spins or the branch weights. In particular it does not rule out a better state far from alignment.

**Proof sketch.** Diagonalize each noise state with a selected top eigenvector labelled $0$. At an aligned basis string $y$, write $h_y$ for the output eigenvalue. Perturb each branch ray as $|0_I\rangle+t\eta_I$ and normalize, where $\eta_I\perp |0_I\rangle$. A first-order off-diagonal entry joins a string $y$ to $y'$ obtained by changing zero labels on a nonempty set $T$. The contributing branches $I$ contain $T$ and satisfy $y|_I=0$. Let $w_I=\mu_I\prod_{s\notin I}q_{s,y_s}$ and let $a_I$ be the corresponding coordinate of $\eta_I$. These branches disappear from the diagonal on moving from $y$ to $y'$, and no other branch can gain mass, so $\Delta=h_y-h_{y'}\ge\sum_I w_I$ (sum over contributing branches).

For $g(x)=-x\log x$, the coefficient of $t^2$ in $\operatorname{Tr}g(H)$ is a sum over these pairs, each counted once, with summand
$$
\bigl(g'(h_{y'})-g'(h_y)\bigr)
\left(\sum_I w_I |a_I|^2-
\frac{|\sum_I w_I a_I|^2}{\Delta}\right).
$$
A zero $\Delta$ contributes zero. The first term in parentheses comes from diagonal mass transfer at order two, the second from the off-diagonal derivative via the divided difference of $g'$. Each summand is nonnegative by Cauchy–Schwarz. If $H_0$ is singular, use a smooth $g$ agreeing with entropy near its positive eigenvalues, but linear through zero with slope larger than any of the positive-eigenvalue derivatives. This lower-bounds the true entropy near the orbit and gives the same signs.

At $y=0$ all branch weights are positive. If $T$ crosses two atoms, a branch meeting but not containing $T$ gives strict slack in $\Delta\ge\sum_I w_I$ and forces every corresponding $a_I$ to vanish in a null direction. A submaximal noise label in a sometimes-erased atom forces the same conclusion. For the remaining coordinates, equality requires identical amplitudes across all branches containing that atom. These are precisely tangent directions to $O$; the atom unitaries act by exact conjugacy. Thus the smooth lower bound has positive-definite Hessian transverse to the compact orbit. Taylor expansion in its normal directions proves the claim.

The same orbit also gives the equality cases in the [known global purity comparison](https://arxiv.org/abs/2307.06894). Purity alone does not determine entropy, so equality classification is not the missing global comparison. The target remains open for unrestricted, independently chosen multipartite retained states.

---

## 3 December 2026: reducing qubit spin alignment to real singlets

[Detailed reduction to completely mixed erased noise and real singlets](spin-alignment-singlet-reduction-20261203.md). The tensor-and-reference construction reduces the original qubit entropy question to a narrower family of physical retained states with only sublinear entropy overhead; it leaves arbitrary singlet multiplicity states and does not solve the global inequality. This is a working mathematical reduction, not Lean-verified.

### 3 December 2026: exact subsingleton-mask entropy

For the source-model family in Leditzky et al., [arXiv:2202.08380v2](https://arxiv.org/abs/2202.08380v2), section 6, when the retained mask has at most one qubit (including an optional empty mask), the exact minimum is \(h(rq)+rqH(p)\), where \(q\) is the smaller eigenvalue of the common qubit background state, \(r\) the total singleton probability, and \(p\) the conditional singleton distribution. Arbitrary mixed retained states and common spectator registers are included. Aligned products attain the bound. The actual finite complex matrix formulation and attainment passed a fresh strict 24-module Lean replay with the three standard axioms only.

- [Written proof](spin-singleton-exact/PROOF-SINGLETON.md)
- [Formalization and replay](spin-singleton-exact/FORMALIZATION.md)
- [Source and scope audit](spin-singleton-exact/SOURCE-AUDIT.md)

This is a restricted-family theorem in the ongoing spin-alignment research programme; the unrestricted conjecture remains open. It is not an additional full-conjecture resolution.
