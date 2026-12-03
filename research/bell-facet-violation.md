# Bipartite Bell facets and quantum advantage

**Status: open.** Living research note, 3 December 2026. This is an account of partial work, not a claimed resolution or a peer-reviewed result.

## The question

Gill's bipartite Bell-facet question asks whether every facet of the finite bipartite local-correlation polytope, other than the elementary positivity facets, is violated by an actual quantum correlation. The problem is listed as IQOQI open problem 26(B) (2005) and as [N17 in the Open Quantum Problems catalogue](https://open-quantum-problems.vercel.app/p/N17). The distinction between finite-dimensional quantum correlations and relaxations is essential. [Ramanathan, arXiv:2004.07673](https://arxiv.org/abs/2004.07673) establishes the almost-quantum analogue, not the actual quantum assertion. [Escolà-Farràs, Calsamiglia and Winter, arXiv:1908.06669](https://arxiv.org/abs/1908.06669) establish the XOR correlation-facet case. Neither settles the general question with arbitrary outputs and marginal terms.

## Necessary conditions obtained from physical quantum strategies

Let a Bell score be bounded above by $K$ on local deterministic strategies, and call a deterministic pair *tight* if it attains $K$. For binary outcomes, write the score as
$$r^Ta+s^Tb+a^TCb,qquad a_i,b_j\in\{-1,1\}.$$

Take any two tight pairs $(a,b),(a',b')$, with changed coordinates $I,J$. On a two-qubit state, encode the two strategies as diagonal local observables and rotate only changed observables. At maximal entanglement, the nonviolation hypothesis implies that the signed bipartite Laplacian
$$L=\begin{pmatrix}\operatorname{diag}(W\mathbf1)&-W\\-W^T&\operatorname{diag}(W^T\mathbf1)\end{pmatrix},\qquad W_{ij}=C_{ij}a_i b_j\quad (i\in I,j\in J),$$
is positive semidefinite. This is an actual Born-rule calculation, not a semidefinite relaxation. Allowing a partially entangled state gives additional marginal-dependent Hessians and a further augmented positive-semidefinite constraint.

Several consequences have been checked locally in Lean 4.36 with warning-as-error and only the standard axioms (propositional extensionality, choice and quotient soundness).

- **Rectangle obstruction.** A proper facet that has three tight corners of a rectangle of full deterministic strategies but not the fourth has a two-qubit quantum violation. Consequently, the tight incidence graph of a putatively nonviolated proper facet must be a disjoint union of complete bipartite components. The proof includes event coverage derived from facet uniqueness, not an extra assumption. (Formal theorems: `no_quantum_advantage_bicliques`, `facet_event_coverage`.)
- **Pairwise tangents and ties.** Arbitrary output alphabets can be handled by restricting each setting to the two actual outcomes used by a tight pair. A shared local two-output tie forces the mixed payoff contrasts across changing opposite settings to vanish. Nonconstant row contrasts supported on at most two opposite settings are thus excluded. (Formal theorems: `no_advantage_pair_tangent`, `no_advantage_tied_contrast`, `no_advantage_two_support`.)
- **Rank and cycle restrictions.** For the graph of nonzero mixed contrasts, let $M_{ij}$ be one quarter of the maximum absolute mixed contrast at edge $ij$. Nonviolation implies
  $$2M_{ij}(u_i-v_j)^2\leq\sum_{kl}M_{kl}(u_k-v_l)^2$$
  for every real potential and every active edge. A strict cut-dominance version excludes one- and two-edge cuts. The weighted-gradient map has rank at most half the number of active edges. (Formal theorems: `no_advantage_facet_cut`, `no_advantage_graph_rank`.)
- **Matched-root rectangles.** When two pairs of tight roots have identical per-setting outcome multisets, the matched opposing-strategy difference vectors lie in the kernel of the corresponding local payoff contrast. This gives a linear-algebraic obstruction whenever those differences span an active output switch. (Formal theorem: `noadv_contrast_spanning_switches`.)

These are necessary constraints on a counterexample to Gill, not a proof that one cannot exist.

## A barrier: the rectangle obstruction is not enough

An exact integer example shows that a proper facet can have no three-corner obstruction at all. In the binary eight-setting-per-party scenario, define the slack $f(a,b)=(1,a)^T P(1,b)$, where

```text
4406   45   85 -237  -21  129  -92  -62  165
   8 -516  -16  -62   71 -460  130   85  300
 216 -329  -33  153 -131  230 -340   87 -101
-111 -337   33 -238 -173  248  128 -324  -54
  15   53 -134 -214  -86   67  -28  -23 -146
   2  -39   39  257  110   25  -31 -359  -16
-391  -53  -91   37  194 -152 -147  147 -368
 226   -8   33 -238 -108 -301  267 -172 -341
  23  136   52  -18 -102 -246 -369 -247 -137
```

Exact enumeration of the 65,536 deterministic pairs gives nonnegative slack, exactly 80 zeros, and rational rank 80 for their homogeneous feature vectors (ambient dimension 81). Every one of the 256 setting/outcome events occurs among the tight pairs. Tight row neighbourhoods are equal or disjoint; there are 51 complete bipartite components. Thus this is a proper facet, and the proposed purely classical universal rectangle criterion is false. These finite checks are exact integer/rational computations, not a Lean theorem. [Reproduce the fixture checks](bell-facet-evidence/README.md).

**It is not a counterexample to Gill.** Number sign vectors by (a_i=1-2\operatorname{bit}_i(k)), least significant bit first; number a pair by (256k_A+k_B). Tight pair indices 38505 and 27030 are antipodal. For the signed Laplacian above with (C=-P_{1:8,1:8}), the potential (u=(1,0,\ldots,0),v=(-1,0,\ldots,0)) has exact quadratic form (-979). Hence this very facet admits an actual two-qubit quantum violation.

## Coherent blocks: beyond two tight roots

The pairwise tests do not exploit all quantum perturbations. An optimal maximally-entangled real projective measurement block can be joined with any tight deterministic scalar strategy as an additional dimension. The enlarged block remains optimal. Let (e) be its scalar basis vector; for each setting choose an orthogonal unit vector (u_i) in an alternate-outcome subspace, and analogously (v_j) for Bob. Transfer the corresponding rank-one projector by a plane rotation between (e) and (u_i).

With rotation rates (x_i,y_j), local mixed contrast (C_{ij}), overlap (O_{ij}=\langle u_i,v_j\rangle), and (D_{ij},E_{ij}) the diagonal trace-loss coefficients of the two individual transfers, the nonviolation condition yields
$$\sum_{ij}(D_{ij}x_i^2+E_{ij}y_j^2-2C_{ij}O_{ij}x_i y_j)\geq0.$$

The underlying arbitrary finite-dimensional and arbitrary-output construction, PVM preservation, Born normalization, score equality and tangent inequality have been checked locally in Lean (theorems `noadv_full_block_tangent`, `noadv_append_tangent`). A five-tight-root qutrit specialization produces optimal blocks continuously by mixing two complementary tight root pairs, and gives additional endpoint kernel identities (`noadv_five_root_qutrit`, `noadv_five_root_kernel`).

## What remains

The outstanding step is to prove that these physical constraints, combined with the full facet-rank requirement, force an independent Bell-affine relation among the tight vertices or exclude a joint outcome event, or to construct an actual nonviolated proper facet. The integer example rules out an otherwise tempting classical shortcut. No general exclusion and no quantum counterexample are established. Computational searches or isolated finite cases cannot settle the unrestricted problem.

Research assisted by AI. The partial Lean results and exact finite checks are distinguished above; no priority, editorial approval or human peer-review claim is made.

---

## 3 December 2026: coherent measurements and a limit of the two-root method

The full Gill question remains **open**. These are mathematical working arguments, not new Lean-verified theorems or audited priority claims. They explain why substantially stronger necessary conditions do not yet close the general case.

### Independent coherent measurements inside a tight outcome box

Fix a tight scalar deterministic word and another Alice word whose Bob best responses form a product of outcome sets. In the binary scenario, gauge the scalar word to all $+1$, and let $I$ be the changed Alice settings. Write $F$ for Bob settings fixed to the opposite label in the box and $J$ for free Bob settings. For each such setting let $c_j$ be the signed interaction column on $I$ and $E_j=\mathbf1^T c_j$. Define
$$
H_j=\operatorname{diag}(c_j)-c_jc_j^T/E_j.
$$
When $E_j=0$, the column vanishes by the two-root tie restriction and can be omitted.

An optimal block of arbitrary dimension may use identity projectors for the changed Alice outcomes and Bob's fixed-opposite settings, and completely arbitrary independent orthogonal projectors $Q_j$ on free Bob settings. Append the scalar root as an extra dimension. Let $X_i$ and $Y_j\in\operatorname{im}Q_j$ be real rank-transfer directions into the block. Minimizing the physical Hessian over each $Y_j$ gives
$$
\operatorname{tr}(XAX^T)+\sum_{j\in J}\operatorname{tr}(Q_jXH_jX^T),\qquad A=\sum_{j\in F}H_j.
$$
Here $X$ has columns $X_i$. Each term follows by completing the square in $\sum_i c_{ij}\langle X_i,Q_jX_i\rangle+E_j\|Y_j\|^2-2\langle Xc_j,Y_j\rangle$.

Nonviolation therefore implies a joint matrix condition:
$$
\exists R_j\succeq0:\quad H_j+R_j\succeq0,\qquad A-\sum_{j\in J}R_j\succeq0.
$$
All choices $G\succeq0,0\preceq G_j\preceq G$ are realizable as $G=X^TX,G_j=X^TQ_jX$ by independent projective dilations of positive contractions on $\operatorname{im} G$. Normalize $\operatorname{tr}G=1$ and dualize the strictly feasible SDP. This is stronger than testing every subset of free settings with scalar choices.

A state with different scalar/block amplitudes supplies a further rank-one correction. Let $d$ be the vector of changed Alice local response losses at the scalar word, and $f_j,e_j$ the scalar and block Bob losses ($f_j+e_j=2E_j$, $e_j=0$ for free settings). Tightness gives $\sum d_i=\sum_F e_j$. For a scalar/block squared-amplitude ratio $t>0$, the same free matrices remain while the budget becomes
$$
A(t)=\frac{t-1}{2}\operatorname{diag}(d)+\sum_F\left[\operatorname{diag}(c_j)-\frac{2t c_jc_j^T}{tf_j+e_j}\right].
$$
Set $v=(d-\sum_F e_jc_j/E_j)/2$ and $\gamma=\sum_F e_jf_j/(4E_j)$. Testing $X(t)=X+y\mathbf1^T/(t-1)$ and taking $t\to1$ gives the additional term $2\langle Xv,y\rangle+\gamma\|y\|^2$. Minimizing over $y$ strengthens the budget from $A$ to $A-vv^T/\gamma$ if $\gamma>0$; if $\gamma=0$, $v=0$ is forced.

**Arbitrary outputs.** The same construction allows a projective decomposition $Q_{jb}$ over all Bob maximizing labels $b$ at the block Alice word. Relative to scalar labels $a_i^0,b_j^0$ and block Alice labels $a_i^*$, use the column $c_{jb}$ with entries
$$
\frac14[W_{ij}(a_i^*,b)+W_{ij}(a_i^0,b_j^0)-W_{ij}(a_i^*,b_j^0)-W_{ij}(a_i^0,b)].
$$
Simultaneously rotate the scalar basis vector towards a sum of mutually orthogonal transfer directions in the chosen label subspaces. Second-order cross terms between distinct labels have zero trace against the fixed Alice block. First-order Alice-Bob terms give the mixed contrasts above. Use half the local payoff losses $d_i,f_{jb},e_j$ (with $e_j$ constant over maximizing labels), giving $E_{jb}=(f_{jb}+e_j)/2=\mathbf1^Tc_{jb}$ and $H_{jb}=\operatorname{diag}(c_{jb})-c_{jb}c_{jb}^T/E_{jb}$. A zero denominator gives the zero matrix by the tied-contrast theorem.

The balanced necessary condition is that there exist symmetric lower envelopes $B_j\preceq H_{jb}$ for all maximizing labels, with $\sum_j B_j\succeq0$. The state-imbalance correction uses augmented matrices
$$
M_{jb}=\begin{pmatrix}H_{jb}&-e_jc_{jb}/(2E_{jb})\\-e_jc_{jb}^T/(2E_{jb})&e_jf_{jb}/(4E_{jb})\end{pmatrix},
\quad M_0=\begin{pmatrix}0&d/2\\d^T/2&0\end{pmatrix}.
$$
Specifically $D_j\preceq M_{jb}$ for all maximizing labels and $M_0+\sum_jD_j\succeq0$. The same trace-one SDP argument applies, now with $G_{jb}\succeq0,\sum_bG_{jb}=G$, realized by projective dilations of the resulting POVMs. These are actual quantum perturbation tests, not an assumption that an almost-quantum point is realizable. A global rank contradiction from the tests remains unproved.

### A structural limit even for singleton tight incidence

When all tight deterministic pairs form a matching, consider their diagonal realization with state $\sum_r\alpha_r|rr\rangle$. The slack operator at zero perturbation is diagonal with kernel spanned by the $|rr\rangle$ basis vectors. Its first variation at coordinate $(r,s)$, $r\ne s$, receives only Alice's $r\leftrightarrow s$ rotation from $|ss\rangle$ and Bob's from $|rr\rangle$. The full second variation, including arbitrary state variations, splits into independent unordered root-pair quadratic forms. Local Schmidt reduction in each two-dimensional sector followed by continuity at equal or zero weights reduces these to ordinary two-root Hessians. More dimensions in this diagonal realization do not give new quadratic tests. This does not rule out higher-order or finite quantum changes.

An explicit family shows why two-root Hessians cannot suffice merely by adding full event coverage and full marginal affine rank. For every even $m\ge6$, let Alice have $m$ binary settings and Bob have $n=2^{m-1}$ settings indexed by even-parity signs $g\in\{-1,1\}^m$. The score is
$$
\sum_{i,g}g_i a_i b_g+s\sum_g b_g,\qquad
s=\frac{m(m-3)}{m-1}=m-2-\delta,\quad \delta=\frac2{m-1}.
$$
Every Alice word has a unique optimal Bob word, with $b_g=-1$ iff $g$ is at Hamming distance at most one from $-a$. Even-parity Alice words have one negative column and odd ones have $m$. The optimal score is always $K=ns+2(m-s)=ns+2m\delta$. Bob words are distinct: recover Alice's word from the unique negative column or the sum of the $m$ negative columns. Every setting pair has all four joint outcomes. The homogeneous marginal rank is $1+m+n$: the Walsh coefficients of the Bob threshold response on each nonempty frequency of size $k$ are $-2^{1-m}(-1)^k(m+1-2k)$, all nonzero; the constant coefficient is nonzero too. Translates over the even-parity subgroup give one independent combination on each complementary frequency pair, and the constant and $m$ singleton frequencies supply $m+1$ additional independent directions.

**Every tight-pair Hessian is PSD for every partially entangled two-qubit state.** For two Alice words at distance $d$, gauge to the first word and restrict to changed settings. Let $p,q$ be state weights with $p+q=1$, and $f_g,e_g$ their positive local Bob losses. Alice's local losses are $2$ for even words and $2(m-2)$ for odd words. If $c_g$ is the signed changed interaction column and $D$ the weighted Alice loss, the Schur complement is
$$
D I_d-4pq\sum_g\frac{c_gc_g^T}{pf_g+qe_g}.
$$
This matrix is permutation invariant on the changed Alice coordinates. Its quadratic form on $\mathbf1$ is $\sum_g f_ge_g(p-q)^2/(pf_g+qe_g)\ge0$, by equality of the two classical scores. On $\mathbf1^\perp$, even-even pairs and odd-odd pairs at distance two have only all-positive columns. Odd-odd pairs at even distance $d\ge4$ have two copies of each column $\mathbf1-2e_i$, with interchanged losses, giving an eigenvalue at least $2(m-2)-8/(d-2)\ge0$. For even-odd pairs at odd distance $d\ge3$, putting $t=p/q>0$, positivity reduces to
$$
(t+m-2)[t(2d-4-\delta)+\delta]\ge8t.
$$
At worst $d=3$; for $m=6$ the difference is the positive quadratic $\frac85t^2-\frac65t+\frac85>0$, and for $m\ge8$ all coefficients are positive. Distance one has no orthogonal complement. Endpoints follow by continuity.

Nevertheless the $m=6$ member has a simple **actual quantum violation**, not detectable by any of the pair Hessians. Here $s=18/5,K=120$. With the maximally entangled qubit pair, take Alice reflections $(Z,-I,X,X,-Z,I)$ with real Pauli matrices $Z,X$. For Bob take $B_g=I$ except the four patterns with $g_2=1,g_6=-1,g_1=-g_5,g_3=g_4$; there take $B_g=(20g_1 Z+21g_3 X)/29$. These are reflections because $20^2+21^2=29^2$. Default score for each pattern is $s-g_2+g_6$, while those four exceptions have score $82/29$ instead of $8/5$. Thus quantum gain over $K$ is exactly
$$
4(82/29-8/5)-24/5=16/145>0.
$$

This family is **not a facet**: only $2^m$ roots, fewer than the required $(m+1)(n+1)-1$ independent homogeneous features. It rules out the proposed shortcut combining pairwise tests, full marginal span, full event coverage and matching incidence. It does not settle Gill. The next step needs the actual full Bell-affine facet rank or quantum tests beyond local quadratic variations.

[Exact checker for the $m=6$ singleton-incidence example](bell-facet-evidence/check_singleton.py) uses only Python standard-library arithmetic.

---

## 3 December 2026: a Lean-checked sufficient condition for actual quantum violation

[Read the two-qubit support-packing criterion and pinned source package](bell-support-packing-evidence/README.md). For a proper binary facet, $N$ Bob settings with a common interaction support of $d$ Alice inputs force actual two-qubit violation if $d(N+1)>2^d$. A separate replay of the eleven modules passed with standard Lean axioms, including the physical Born-score bridge and parity corollary. This is a scoped theorem; the general bipartite facet question remains open.

### 3 December 2026: two asymmetric setting/output regimes

A strict two-qubit quantum violation is proved for every proper finite bipartite Bell facet when one party has either two settings with arbitrary finite outcomes or three binary settings, with the other party's settings and outcomes unrestricted. The exact original-score proof, prior-work boundaries and fresh 14-module Lean replay are in [the grouped asymmetric cases](bell-asymmetric-cases-evidence/README.md). The unrestricted Gill problem remains open; no priority claim is made.

### 3 December 2026: global binary interaction constraints

[Electrical leverage and mutual forcing](gill-electrical-20261203/README.md) gives a strict quantum violation criterion for binary outcomes with unrestricted finite settings and a rank threshold, proved on the original two-qubit scores. All 22 local modules passed independent strict Lean replay with standard axioms. The unrestricted Gill problem remains open, and cited prior cut arguments are not counted as new.

### 3 December 2026: a separate full conjecture resolved

The same research led to a fully verified counterexample to the related but distinct Faleiro–Hirsch–Zambrini Cruzeiro–Gisin strict-gap conjecture for outcome-equality facets. [Catalogue and paper](../catalogue/outcome-equality-bell-facet.md), with exact local 5 and quantum/no-signalling/signalling 6, both genuine facet dimensions. The original unrestricted Gill quantum-advantage question remains open.

## 3 December 2026: infinite family of equality-projected and ordinary Bell facets

The fixed four-output counterexample extends to every integer k≥4 (k+6 inputs per party). These inequalities are proper facets both in the equality-projected local polytope and in the original local joint-probability polytope. Their local optimum is k+1 and the quantum, nonsignalling and signalling maxima all equal k+2. The same local dimension-four quantum strategy, with reserved deterministic outputs and inputs, suffices for the whole family. The original fixed example, paper and proof pins remain unchanged; this is a strengthening of the same strict-gap counterexample rather than a new solved conjecture. It does not resolve Gill's lower-clause question or claim the first general Bell facet of this kind.

- [Projected family proof](outcome-equality-infinite-family/PROOF.md) · [Ordinary facet lift proof](outcome-equality-infinite-family/ORDINARY-LIFT.md)
- [Exact source and replay](outcome-equality-infinite-family/README.md): the arbitrary-k endpoint for k≥4 passed strict Lean, and the 9 newly projected and 5 newly ordinary modules were freshly replayed with previously checked base dependencies. Independently audited mathematics; no human review or new registry entry claimed.
