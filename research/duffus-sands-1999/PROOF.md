# The asymptotic exponential-mean problem of Duffus and Sands (1999)

**Scope.** Duffus and Sands, *An inequality for the sizes of prime filters of finite distributive lattices*, Discrete Mathematics 201 (1999), 89–99, DOI [10.1016/S0012-365X(98)00313-6](https://doi.org/10.1016/S0012-365X(98)00313-6), [author's reprint](https://www.math.emory.edu/~dwight/papers/10-DS-Inequality.pdf), p. 98, final Problem, ask whether their inequality (7) holds for every fixed base c>1 on all sufficiently large finite distributive lattices. The proof below answers precisely this problem affirmatively. It does NOT assert (3) on arbitrary nondistributive lattices, determine the optimal universal base in (7), or settle Frankl's conjecture.

## Theorem
For every real c>1 there is an integer M(c) such that, for every finite distributive lattice L of size m≥M(c), writing J(L) for its literal join-irreducible elements and u(b)=|{x∈L:b≤x}|, one has
[
\sum_{b\in J(L)}c^{u(b)}\ge |J(L)|c^{m/2}.
]
In fact the sub-sum over the minimal members of J(L) already suffices.

## Proof
By Birkhoff representation, L is the lattice of all order ideals of the finite poset P=J(L). Let m count these ideals and u(b) count those containing b. Put q=√c>1.

For each minimal a∈P define
[
\delta_a=\#\{I\text{ an ideal}:\exists b\in I,\ a<b\}.
]
Deleting/adding a is a bijection between ideals not containing a and ideals containing a but no strict successor of a. Hence 2u(a)=m+δ_a. Also δ_a≥n_a, where n_a is the number of strict successors of a: the distinct principal ideals ↓b for b>a all contribute; and δ_a≥u(b) whenever b>a. In particular δ_a=0 exactly when a has no successor.

Choose integers N,R≥1 depending only on q such that q^d−1≥d for every d≥N, and R(q−1)≥N. Such integers exist by elementary exponential growth. We may take N≥2. Set M(c)=N·2^(N R). Assume m≥M(c).

Partition the nonminimal members b of P into H, for which some minimal predecessor a has δ_a≥N, and S, the rest. Charge one unit for each member of H to such a large-surplus predecessor. Each large predecessor a receives at most n_a≤δ_a≤q^(δ_a)−1.

Now fix b∈S. Let r_b be the number of minimal predecessors of b. They are nonempty, all have 1≤δ_a<N, and each cone ↑a has cardinal n_a+1≤N. Every x≤b lies above a minimal predecessor of b. Hence |↓b|≤Nr_b. For any order ideal I the pair (I∪↓b, I∩↓b) determines I: outside ↓b membership is determined by the first part, inside by the second. The first part is an ideal containing b and the second a subset of ↓b. Therefore
[
m\le u(b)2^{|\downarrow b|}\le u(b)2^{Nr_b}<N2^{Nr_b}.
]
Here u(b)≤δ_a<N using a minimal predecessor. Since m≥N2^(NR), necessarily r_b≥R. Split b's unit charge uniformly among its minimal predecessors. Each small positive-surplus minimal a receives at most n_a/R≤N/R≤q−1≤q^(δ_a)−1. Minima with δ_a=0 receive nothing.

All nonminimal elements have been charged exactly one unit. Consequently
[
|P|\le\sum_{a\text{ minimal}}q^{\delta_a}.
]
Multiplying by q^m and using 2u(a)=m+δ_a gives the desired inequality, even using only minimal a, since c^{u(a)}=q^{2u(a)}.

For formalization the same charging argument uses elementary finite double counting instead of fractional assignments: large-cone cardinal bound by a union bound, and R|S|≤N·#(small positive minima) from counting predecessor pairs. No estimates depend on poset dimension, no numerical trial, and no compactness or unverified asymptotic inference.

## Source/provenance
The original theorem with base 4 and the exact final Problem are on pp. 89–90 and 98 respectively. The proof strengthens the authors' original use of minimal join-irreducible filter excess by sharing the cost of a low-surplus element among its many minimal predecessors, using the explicit ideal-count injection. A bounded initial literature search did not find a resolution of this final problem (independent agent review concurs); priority is not yet established exhaustively. Byline intended: Jaime Nistal; mathematical research assisted by OpenAI Codex. Private draft. No public claim or submission yet.
