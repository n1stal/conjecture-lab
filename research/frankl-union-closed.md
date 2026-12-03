# Frankl’s union-closed sets conjecture

**Status:** Open.

**Research log:** 3 December 2026.

**Scope:** The full conjecture, not a bounded-size or restricted-class relaxation.

These are working mathematical notes, with AI-assisted exploration. The partial arguments below are not a solution to Frankl's conjecture; no novelty claim is made for any individual lemma.

## Problem and context

A finite family `F` of subsets of a finite ground set is **union-closed** if $A,B\in F$ implies $A\cup B\in F$. The conjecture asks whether, whenever $F$ contains a nonempty member, there exists $x\in\bigcup F$ with

$$
2|\{A\in F:x\in A\}|\ge |F|.
$$

The source is Peter Frankl, *Extremal Set Systems*, Handbook of Combinatorics, chapter 24 (1995), p. 1296, Conjecture 2.1, attributed there to 1979. [Primary source](https://www.math.ucdavis.edu/~deloera/MISC/LA-BIBLIO/trunk/Bollobas/Bollobas.pdf). It is stated in the equivalent intersection-closed form, asking that some element have frequency at most half. Taking complements in a fixed ground set gives the formulation above.

For background, see Bruhn and Schaudt, [*The journey of the union-closed sets conjecture*](https://www.uni-ulm.de/fileadmin/website_uni_ulm/mawi.inst.081/Henning/UCSurvey.pdf); Gilmer's [2022 entropy breakthrough](https://arxiv.org/abs/2211.09055); recent entropy bounds and their limitations in [Jiang](https://arxiv.org/abs/2609.08291) and [Costa–Sadhu](https://arxiv.org/abs/2610.02295); and structural reductions for minimal lattices in [Bouchard](https://arxiv.org/abs/2503.00277). The cited recent entropy work establishes/reports bounds near $0.38288525$, far below the requested $1/2$.

## 1. Amplification by identifying shared coordinates

Write $N=|F|=2t+1$ and suppose two coordinates $x,y$ each occur $t$ times. Their four trace counts have the form

$$
M=\begin{pmatrix}a&b\\ b&d\end{pmatrix},\qquad a=d+1,\quad b=t-d.
$$

Take copies of $F$, identifying $y_i=x_{i+1}$ in a cycle. The resulting family of assignments that satisfy every local copy is union-closed: each local projection commutes with union. It has partition function $\operatorname{tr}(M^L)$ for a cycle of length $L$. The local trace weights are the entries of $M^{L-1}$.

The obstruction is that suppressing the shared coordinates can raise the frequencies of coordinates private to a copy. Negative pairwise correlations with the shared roles can be dangerous; therefore a proof controlling only the shared roles is insufficient.

### A four-factor calculation (Lean-checked arithmetic)

A specific balanced trace table on three shared roles illustrates that multirole gluing can overcome this obstacle in a restricted setting. Suppose the counts per individual trace depend only on its cardinality $s$:

$$
m_0=k+1,\quad m_1=m_2=k+2,\quad m_3=k,
\qquad N=8k+13,\quad t=4k+6,
$$

where $k$ is a positive integer. All three shared roles have count $t$. Suppose every private coordinate occurs at most $t-1$ times. Place four copies of the relation at the vertices of $K_4$, sharing the three roles along the three colors of a proper edge-coloring. There are no separate copies of the shared bits.

For a root factor with trace size $s$, summing over the three remaining edge variables gives a weight $W_s$:

$$
\begin{aligned}
W_0&=8k^3+42k^2+75k+45,\\
W_1&=8k^3+40k^2+65k+34,\\
W_2&=8k^3+38k^2+60k+32,\\
W_3&=8k^3+36k^2+60k+32.
\end{aligned}
$$

Let

$$
D=(k+1)W_0+3(k+2)(W_1+W_2)+kW_3,
\quad C=(k+2)W_1+2(k+2)W_2+kW_3.
$$

Here $D$ is the partition function and $C/D$ a shared frequency. The weights strictly decrease with $s$. Because the top row contains each used private coordinate, at least one of its appearances has weight $W_3$. Given at most $t-1$ appearances, the maximum possible weighted count is bounded by

$$
B=(k+1)W_0+(3k+3)W_1+W_3.
$$

The resulting identities are

$$
tD-NC=32k^4+160k^3+319k^2+296k+98>0,
$$
$$
tD-NB=16k^4+206k^3+620k^2+731k+319>0.
$$

Thus **under these trace assumptions**, every used coordinate of the glued family has frequency strictly less than $t/N$.

**Verification boundary:** Lean 4 checked the four polynomial evaluations, weight ordering, deficit identities and positivity for rational $k>0$, using only standard axioms. The combinatorial gluing argument and its interpretation above are written mathematics, not part of that formal certificate. This trace model is not a counterexample to Frankl; in particular, no actual all-rare family with the assumed trace counts has been exhibited. The calculation does not extend automatically to arbitrary trace tables.

## 2. Cubical cloning and its endpoint

For $A\in F$, define its upward free coordinates

$$
D(A)=\{i\notin A:A\cup\{i\}\in F\}.
$$

Union closure implies $A\cup S\in F$ for every $S\subseteq D(A)$.

Replace coordinate $i$ by $m_i\ge1$ clones and require every transversal selecting one clone of each original coordinate to represent a member of $F$. This lift is union-closed. Put $r_i=2^{m_i}-1$. Its cardinality is exactly

$$
Z=\sum_{A\in F}\prod_{i\in D(A)}r_i.
$$

Indeed, every lifted row has a unique lower row $A$, obtained by taking all-zero choices in mixed clone classes. Each upward-free coordinate can take any clone pattern except all ones; other coordinates are fixed.

Under the lower-row law proportional to those products, put $o_i=\Pr(i\in A)$, $s_i=\Pr(i\in D(A))$. A given clone has frequency

$$
q_i=o_i+\frac{1-1/r_i}{2}s_i.
$$

Treating the weighting expression as a continuous function of the positive parameters, differentiation gives the exact own-coordinate identity

$$
\frac{\partial q_i}{\partial\log r_i}=(1/2-q_i)s_i.
$$

So clone multiplicity alone cannot take an initially rare coordinate through $1/2$ when all other parameters are fixed. Cross-coordinate effects are the difficult part.

A useful endpoint obstruction follows directly from union closure. For every $A,B\in F$,

$$
D(A\cup B)\supseteq(D(A)\setminus B)\cup(D(B)\setminus A).
$$

Choose a positive weighted free dimension $d(A)=\sum_{i\in D(A)}w_i$, and sample $A,B$ independently from the maximizers of $d$, whose common value is $d_{\max}>0$. The inequality above, followed by expectation, yields

$$
\sum_i w_i s_i(2o_i+s_i)\ge\sum_i w_i s_i=d_{\max}.
$$

Some role with $s_i>0$ therefore satisfies $o_i+s_i/2\ge1/2$. Hence selecting only maximum-dimensional cubes cannot provide a strictly all-rare endpoint.

**Verification:** written mathematical proofs; not Lean-certified here.

## 3. Entropy and conditional cube structure

Let $X$ be uniform on $F\subseteq\{0,1\}^n$, all entropies in bits, $H=H(X)$, and define the dual total correlation

$$
DTC(X)=H(X)-\sum_i H(X_i\mid X_{-i}).
$$

Suppose $p_{\max}\le1/2-\delta$, where $\delta>0$. The following conditional-entropy estimate is a working mathematical lemma:

$$
2\delta H
\le (1+2\delta)k +
(9+6\delta)\frac{n\,DTC(X)}{k+1}
\qquad(0\le k<n).
$$

**Proof sketch.** Averaging over control subsets $S$ of size $k$ and using monotonicity of the averaged conditional entropy sequence gives a choice for which the sum of marginal-versus-full-conditional entropy gaps is at most $nDTC/(k+1)$. Denote this upper bound by $\varepsilon n$. Conditional on a trace of $S$, the residual law is uniform on its fiber. A full-conditional bit is either deterministic or fair. Consequently the gap for a conditional marginal $p$ is at least $g(p)=h(p)-2\min(p,1-p)$, which bounds its distance to $\{0,1/2,1\}$. Rounding to these three states introduces total expected error at most $\varepsilon n$, and the expected number of rounded-free bits is at least $H-k-3\varepsilon n$.

Choose two independent control traces; within their fibers sample the two rows sequentially, coupling their native conditional bits by a common uniform threshold. The marginals of both rows remain the original uniform law. Their union is in $F$. The rounded-free bits of the union expand in expectation by a factor at least $1+2\delta$, less an error $2\varepsilon n$. Binary entropy estimates for the sequential coupling lose at most another $4\varepsilon n$ relative to this ideal free count. Since the union has entropy at most $H$, rearrangement gives the displayed bound.

In particular, taking $k=\lfloor\delta H/(1+2\delta)\rfloor<n$ implies

$$
DTC(X)>\frac{\delta^2 H^2}{(1+2\delta)(9+6\delta)n}.
$$

This only excludes sufficiently low-dependence hypothetical counterexamples; the high-dependence regime remains unresolved. It does not improve the best known universal frequency bound by itself. For context on entropy decomposition into mixtures of approximately product measures, see [Austin](https://arxiv.org/abs/1809.10272).

**Verification:** mathematical derivation, not Lean-certified or independently audited here.

## 4. Other structural routes and barriers

- **Logarithmic Möbius coefficients.** In a finite union lattice with bottom, write $\log|\downarrow B|=\sum_{0<A\le B}\lambda_A$ by Möbius inversion. If all coefficients are nonnegative, the uniform law is a compound-Poisson join law: the probability of avoiding a principal threshold is the exponential of the negative sum of relevant rates. A minimal nonzero atom has rate $\log2$. Any coordinate it contains then has frequency at least $1/2$. This proves the half bound under the stated sign hypothesis only. Negative coefficients occur, even in benign lattices; controlling their cancellation is open in this approach.
- **Self-certifying role gates.** Choose a hitting set $C$ so every nonempty row meets $C$, and for each $x\in C$ a witness $A_x\in F$ with $A_x\cap C=\{x\}$. In a product of $m$ copies, require any occurrence of $x$ to be certified by every row in a dedicated block of $r_x$ copies containing $A_x$. This is union-closed. For nonempty disjoint witness blocks with total length at most $m$, and active trace $S\subseteq C$, write $F_S=\{A\in F:A\cap C\subseteq S\}$. The exact count is
  $$
  Z_S=|F_S|^{m-\sum_{x\in S}r_x}\prod_{x\in S}|F_S\cap\uparrow A_x|^{r_x}.
  $$
  The gate marginals can be studied through these finite partition functions, but the private-coordinate conditional frequencies must still be controlled.
- **General role-mixed networks.** Requiring every local trace to lie in $F$ preserves union closure, including when all roles are shared. However, approximate-cavity calculations and finite numerical screens do not certify any general suppression: strong dependence, uneven conditional weights and competing phases can defeat them.
- **Projection.** Deleting a coordinate merges precisely its double fibers; this gives exact count updates in one-coordinate projection. It may suppress some frequencies and raise others. No simultaneous transfer inequality across all critical and private coordinates has been established.

All four bullets are written research observations or proposed routes, not formally certified full results.

## Next steps

1. Seek a shared-role network with rigorous simultaneous suppression, including every private coordinate; do not infer a theorem from favorable moment tables.
2. Investigate closure-specific constraints on conditional fibers and signed Möbius cancellation, rather than optimizing unrestricted trace distributions.
3. Close the high-dependence gap of the entropy estimate, or identify a precise structural reduction that makes that gap tractable.
4. Formalize any complete argument in Lean and obtain independent mathematical and source review before making a resolution claim.

**The conjecture is not solved.**

---

## Frankl: ordinary and monotone-weighted abundance have the same sharp constant

**3 December 2026 · Jaime Nistal with Codex · research notebook**

Frankl’s union-closed sets conjecture is still open. This entry settles a comparison between two formulations; it does not prove that the common abundance is one half.

### What the proof establishes

Fix a real number $c$. The following universal assertions are equivalent:

1. In every finite union-closed family with nonempty ground support, some element occurs in at least a $c$ fraction of its sets.
2. In every such family with probability masses $\mu(A)$ satisfying $\mu(A)\leq\mu(B)$ whenever $A\subseteq B$, some element occurs with probability at least $c$.

The equivalence holds both when the empty set is permitted as a row and when it is forbidden, treating the conventions separately. Consequently the two optimal constants, $c_{\mathrm{mon}}$ and $c_{\mathrm{UC}}$, coincide. Neither constant is evaluated here. The exact Lean 4.36.0 theorem is `FranklWeighted.monotone_iff_uniform` in `FranklEquivalenceWF.lean`; its finite approximation is `FranklWeighted.finite_reduction` in `WeightedProductWF.lean`. Both replayed with only `propext`, `Classical.choice`, and `Quot.sound` (mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`).

### Why it works

Take $m$ independent sets with law $\mu$. A tuple $(A_1,\ldots,A_m)$ is an ordinary set on $m$ disjoint copies of the original ground set. For every $t>0$, the nonempty levels

$$U_t=\left\{(A_1,\ldots,A_m):\prod_{j=1}^m\mu(A_j)\geq t\right\}$$

are upper sets in the product family, hence union-closed; they are also symmetric under permuting copies. The product distribution is a mixture of uniform distributions on these levels: a tuple of mass $u$ belongs to the levels for exactly $0<t\leq u$.

Let $p_i$ be the original occurrence probability of coordinate $i$ and $H_i$ its empirical frequency among the $m$ copies. For a ground set of size $n$, independence gives

$$\mathbb E\sum_i(H_i-p_i)^2=\frac1m\sum_i p_i(1-p_i)\leq\frac{n}{4m}.$$

At least one nonempty level has mean squared error no greater than this. By its block symmetry, the uniform frequency of coordinate $(j,i)$ equals the level mean of $H_i$; Cauchy–Schwarz bounds its distance from $p_i$ by $\sqrt{n/(4m)}$. Thus, if *all* weighted abundances were strictly below $c$, a sufficiently large $m$ would give an ordinary nontrivial union-closed family whose *every* abundance is below $c$. The converse is immediate by taking uniform weights.

### Scope and credit

[The 2016 Polymath11 discussion](https://gowers.wordpress.com/2016/02/22/func4-further-variants/) explicitly records the ordinary-to-monotone-weighted implication as unresolved there (Tobias Fritz, comment of 18 March). [Lluis Eriksson, §7, question 1](https://airr.science/papers/ARR-2026-21G0J109ZB9CASZE/versions/v1/ARR-2026-21G0J109ZB9CASZE-v1.pdf#page=12) asks about equality of the optimal constants. Monotonicity on the support is essential to this construction: [Yimeng Wang’s counterexamples](https://arxiv.org/abs/2609.25101) concern the weaker minimum-on-unions condition, not this question. This is a notebook record, not a claim to have resolved Frankl or established historical priority.

Wang explicitly notes the characterization by union-closed positive superlevel families and uses disjoint-ground-set powers for the empty-set convention. The step here is the symmetric product-law variance selection for isotone masses. [Pinned Lean evidence and replay instructions](frankl-weighted-evidence/README.md).

### 3 December 2026: exact weighted projection and frequency propagation

Two general finite-set theorems now have complete strict Lean proofs and independent fresh replays. The first reduces the uniform abundance question to a single weighting certificate for every masked join image and every isotone law; see [the projected certificate](frankl-projected-certificate-evidence/PROOF.md). The second proves that any valid universal abundance constant propagates logarithmically to many coordinates below that constant; see [the quantitative frequency theorem](frankl-frequency-propagation-evidence/PROOF.md), including Das–Wu §4.2 and the sharp asymptotic implication. Neither establishes the half-frequency conjecture.

### 3 December 2026: entropy and uniform-generator reductions

[Trace entropy and rank-profile constraints](frankl-trace-entropy-20261203/PROOF.md) strengthen frequency propagation to at least (c−p)/(1−p)·log₂ N elements above any p<c, assuming the universal abundance bound c. The common weighting theorem controls every actual union-closed subfamily with a logarithmic cardinality penalty. [Uniform-generator reduction](frankl-uniform-generators-20261203/PROOF.md) proves that the universal conjecture is equivalent to its restriction to families generated by positive equicardinal antichains. Fresh independent strict Lean replays passed for both packages. Neither establishes c=1/2 or a stronger unconditional numerical abundance bound.

## 3 December 2026: unconditional universal lower bound 0.38318

**Completed theorem, not the full conjecture.** Every finite nonempty union-closed family containing a nonempty member has an element belonging to strictly more than 19159/50000 = 0.38318 of its members. Thus the universal infimum is at least 0.38318. The target of 1/2 remains open.

The argument combines independent, sequentially coupled, and status-conditioned sampling; an exact entropy-recovery inequality and rational finite certificates give the improvement. The endpoint `FranklEntropy.Packed38318.union_closed_frequency_gt_38318` passed strict Lean kernel checking with only the three standard axioms. An independent check reproduced the endpoint against the checked dependencies and verified all 3,286 file hashes and the 3,280-module closure; a second full cold replay of the entire closure has not been claimed.

- Mathematical manuscript: [PDF](../papers/frankl-union-closed/paper.pdf) · [LaTeX](../papers/frankl-union-closed/paper.tex)
- [Reproducibility instructions and exact source archive](frankl-bound-38318/README.md)

The [November 2026 Quantavane announcement](https://quantavane.com/major-results/union-closed-sets-conjecture/) gives 0.38317525996679…; our rational bound is slightly larger than that announced value. This is a comparison to the identified public announcement, not a claim of global priority or a proof of the full Frankl conjecture. The new theorem has not yet undergone Palomar or human peer review. The open notebook remains the primary location for further strengthening and unresolved approaches.

### Same-day literature update (3 December 2026)

Xuyang Peng, [*Frequent elements in union-closed families via random prefixes and coupled unions*](https://hexagonmath.org/2612.00255), reports a universal bound above 0.384521259966797796…, with [accompanying Lean proof](https://github.com/Galuisss/frankl-verification). This exceeds the bound established here. We preserve our original 0.38318 theorem, manuscript and certificate as an independently developed approach, without claiming a record. Current research is investigating the random-prefix coupling and its possible strengthening; we have not independently cold-replayed Peng’s full formal proof.
