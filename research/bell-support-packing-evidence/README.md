# A two-qubit violation criterion for binary Bell facets
**Conjecture Lab · Research in progress · 3 December 2026**  
Jaime Nistal, with AI-assisted research and formalization (OpenAI Codex).

[Gill’s problem, IQOQI 26.B](https://oqp.iqoqi.oeaw.ac.at/bell-inequalities-holding-for-all-quantum-states/) asks, in its bipartite form, whether every facet of the local correlation polytope other than positivity has a strict quantum violation. The number of settings and outcomes is finite but unrestricted. This note proves a sufficient condition with *two outcomes*. It does not settle the unrestricted question or assert historical priority.

## The checked statement
Let Alice’s and Bob’s finite setting sets be `X` and `Y`, with outcomes 0 and 1. Write the score on deterministic responses as
$$B(a,b)=\sum_{x,y}W_{xy}(a_x,b_y)\le L.$$
Suppose equality defines a proper facet: its tight deterministic points span a hyperplane in the affine space of local correlations, and its slack is not proportional to any single-event probability. One-party marginal terms are allowed.

Define the mixed difference
$$C_{xy}=W_{xy}(0,0)-W_{xy}(0,1)-W_{xy}(1,0)+W_{xy}(1,1).$$
Suppose that for each of $N\ge1$ distinct Bob settings the set $\{x:C_{xy}\ne0\}$ is the **same** nonempty set $S$, of size $d$. The coefficients and signs may differ between these settings. Settings outside this group are unrestricted.

**If $d(N+1)>2^d$, the facet is strictly violated by local measurements on an entangled pair of qubits.** For example, two columns with the same three-element support suffice. At equality this criterion alone says nothing.

**Parity consequence.** Suppose $d\ge3$ and that, for a reference column, every sign pattern produced on $S$ by flipping an even subset of all Alice outputs occurs among the same-support columns, up to simultaneously negating a whole column. Then the same two-qubit conclusion holds. It suffices to have this covariance of the actual coefficients; no assumption about the quantum relaxation or a particular game construction is needed.

## Why the count works
1. Assume no two-qubit violation. On the tight deterministic strategies, an optimal response to a given column is fixed by the sign of its local payoff difference, except at a tie. Two Alice words participating in ties for that column must agree on its entire support. Otherwise one can use two tight strategies as the diagonal of an entangled qubit trial strategy. Rotation of the local measurement bases gives a positive-semidefinite quadratic form with a zero diagonal entry at the tied setting; its mixed entry would be nonzero, an impossibility. This is the checked `no_advantage_tied_contrast` lemma.
2. For column $j$, let $t^j$ be that common tie pattern (arbitrary if no participating tie exists). The $1+d+dN$ functions $1$, $a_i$, and $(a_i-t_i^j)b_j$, for $i\in S$ and the selected $j$, are linearly independent as Bell-affine functions; the last ones have distinct mixed monomials. On the tight strategies they depend only on the $d$ bits $a|_S$: the response is fixed away from a tie and the shifted factor vanishes at a tie. Restriction to a facet can kill at most one independent affine function. Therefore $d+dN\le2^d$, as claimed.
3. For the parity consequence, at least $2^{d-1}$ distinct sign patterns occur on $S$. At most two can specify a given nonzero column up to its overall sign. Thus $2^{d-1}\le 2N$, which contradicts $d(N+1)\le2^d$ for $d\ge3$.

## What Lean checks
[SupportPackingBridge.lean](SupportPackingBridge.lean), theorem `GillBell.Packing.physical_surplus_violation`, goes from the original deterministic facet and coefficient hypotheses to a strict inequality for the actual two-qubit Born score. [SupportPackingParity.lean](SupportPackingParity.lean) proves the parity consequence. [SupportPacking.lean](SupportPacking.lean) proves the rank estimate. [CornerPhysics.lean](CornerPhysics.lean) and [CornerGeneral.lean](CornerGeneral.lean) define the state, orthogonal measurement bases, normalized Born probabilities, and score. The proof is existential; it does not give numerical angles for every input. All three final theorem audits use only `propext`, `Classical.choice`, and `Quot.sound`.

**Replay:** With [elan](https://github.com/leanprover/elan) and Git installed, run `bash replay.sh` from this directory. The pinned toolchain is Lean 4.36.0, Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`; the package includes all local Lean sources and SHA-256 hashes. Dependencies and caches require network on a first run.

**Related work:** [Escolà-Farràs, Calsamiglia and Winter](https://arxiv.org/abs/1908.06669) treat tight two-party correlation (XOR) inequalities. [Ramanathan](https://arxiv.org/abs/2004.07673) treats all two-party proper facets for the larger *almost-quantum* set. Our stated criterion allows marginals and concludes a finite-dimensional quantum violation; it does not imply either larger theorem.
