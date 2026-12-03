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
