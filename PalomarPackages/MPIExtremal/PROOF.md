# Exact upper and lower extremal bounds for linear extensions

**Jaime Nistal; mathematical research and formalization by OpenAI Codex agents.**

## Statement

Colin McDiarmid, David Penman and Vasileios Iliopoulos, *Linear Extensions and Comparable Pairs in Partial Orders*, Order **35** (2018), 403–420 ([DOI](https://doi.org/10.1007/s11083-017-9439-y); [arXiv:1603.02901](https://arxiv.org/abs/1603.02901)), ask in Section 7, Conjecture 12(b), whether the balanced ordinal sum of k antichains maximizes the number of linear extensions among all posets on the same ground set having at least as many comparable pairs.

We prove the exact finite Conjecture 12(b) and its complementary lower-bound Conjecture 13(b) for all positive n and k≥2 (indeed also for empty ground sets or blocks). We also prove the asymptotic statement Conjecture 13(a), as printed. No bounded search is used.

Write n=kq+r, 0≤r<k. Let B be the ordinal sum of k antichains, with k−r of size q and r of size q+1. Then
\[
e(B)=(q!)^{k-r}((q+1)!)^r,\qquad
2\operatorname{comp}(B)=n^2-(k-r)q^2-r(q+1)^2.
\]
The first formula holds because the elements within each antichain may be listed in arbitrary order, but the order of the blocks is forced. For the second, pairs from different blocks are exactly the comparable ones, each unordered pair counted twice in the ordered count.

**Theorem 12(b).** If P is any n-element poset with comp(P)≥comp(B), then e(P)≤e(B).

Let C instead be the disjoint union of k chains of those same balanced sizes. Its exact counts are
\[
e(C)=\frac{n!}{(q!)^{k-r}((q+1)!)^r},\qquad
2\operatorname{comp}(C)=(k-r)q^2+r(q+1)^2-n.
\]
**Theorem 13(b).** If comp(P)≤comp(C), then e(P)≥e(C).

Let f⁻(n,δ) denote the least number of linear extensions among n-element partial orders with at most δ times the total number of unordered pairs comparable.

**Theorem 13(a).** For each integer k≥2, \[
\lim_{n\to\infty} f^-(n,1/k)^{1/n}=k.
\]

## 1. A local deletion inequality

For v∈P, let d(v) be its number of incomparable elements, put w(v)=d(v)+1, and define P−v by restricting the order. Every linear extension of P restricts to a linear extension of P−v. For any fixed latter extension, the rank of v in an extension of P lies in an interval of at most w(v) positions: all its strict predecessors must occur before it and all its strict successors after it. In detail, if the number of strict predecessors is a(v), the zero-based position of v lies between a(v) and a(v)+d(v), inclusive. The restricted order together with this position determines the full extension uniquely. Thus
\[
e(P)\le w(v)e(P-v).\tag{1}
\]
This is the insertion observation used in the source's Observation 3 and Lemma 4. The extra step here is to use it with a carefully chosen deletion order.

## 2. A factorial potential

For integer t≥1 define
\[
\phi(t)=\frac{\log(t!)}{t},\qquad \phi(0)=0.
\]
The identity tφ(t)−(t−1)φ(t−1)=log t holds for t≥1.

Let G be the incomparability graph of P and define
\[
\Phi(G)=\sum_{u\in V(G)}\phi(w(u)).
\]
Deletion of v removes its own contribution and decreases each neighbor's width by one. Therefore, writing D(v)=Φ(G)−Φ(G−v), we have
\[
D(v)=\phi(w(v))+\sum_{u\sim v}
\big[\phi(w(u))-\phi(w(u)-1)\big].
\]
Summing over v and using d(u)=w(u)−1 gives
\[
\begin{aligned}
\sum_v D(v)&=\sum_u\{\phi(w(u))+(w(u)-1)[\phi(w(u))-\phi(w(u)-1)]\}\\
&=\sum_u\log w(u).
\end{aligned}
\]
If the graph is nonempty there is a vertex v with D(v)≥log w(v). Inducting on |P|, with e(∅)=1, and applying (1) for this vertex, gives the degree-sensitive inequality
\[
e(P)\le\exp \Phi(G)=\prod_{v\in P}\big(w(v)!\big)^{1/w(v)}.\tag{2}
\]
This argument is self-contained. The degree-sensitive bound is also compatible with the classical Brégman permanent bound applied to the matrix of possible ranks, but no permanent theorem is needed here.

## 3. Discrete concavity

Set δ(t)=φ(t+1)−φ(t) and ℓ(t)=log(t+1)−log t for t≥1. The factorial identity gives
\[
(t+2)\delta(t+1)=t\delta(t)+\ell(t+1).\tag{3}
\]
Now ℓ(t)>0 and ℓ(t+1)≤ℓ(t), since (t+2)/(t+1)≤(t+1)/t. Also 2δ(1)=ℓ(1). Inductively, if ℓ(t)≤2δ(t), then
\[
(t+2)\,2\delta(t+1)=2t\delta(t)+2\ell(t+1)\ge (t+2)\ell(t+1).
\]
Consequently ℓ(t)≤2δ(t) for all t≥1. Equation (3) then gives δ(t+1)≤δ(t) and δ(t)≥0.

It follows, by telescoping the monotone forward differences, that the affine line through (q,φ(q)) and (q+1,φ(q+1)) lies above φ at every positive integer argument:
\[
\phi(t)\le\phi(q)+(t-q)\delta(q),\qquad q,t\ge1.\tag{4}
\]

## 4. The exact extremal inequality

Every pair of distinct elements is either comparable or incomparable, and so
\[
\sum_v w(v)=n+2\Big(\binom{n}{2}-\operatorname{comp}(P)\Big)
=n^2-2\operatorname{comp}(P).
\]
The assumed comparability threshold implies
\[
\sum_v w(v)\le (k-r)q^2+r(q+1)^2.
\]
If q=0, the right side is n, while every width is at least one. Hence every width equals one, P is a chain, and e(P)≤1=e(B).

Now q≥1. Put a=(k−r)q and b=r(q+1), so a+b=n and the width bound is Σw(v)≤aq+b(q+1). Summing (4) and using δ(q)≥0,
\[
\begin{aligned}
\Phi(G)&\le n\phi(q)+\big(\sum_v w(v)-nq\big)\delta(q)\\
&\le n\phi(q)+b\delta(q)\\
&=a\phi(q)+b\phi(q+1)\\
&=(k-r)\log(q!)+r\log((q+1)!).
\end{aligned}
\]
Exponentiation and (2) yield
\[
e(P)\le(q!)^{k-r}((q+1)!)^r=e(B).
\]
This proves Conjecture 12(b). ∎


## 5. A complementary deletion inequality

For the lower bound, write c(v) for the number of elements distinct from v comparable to it, and s(v)=c(v)+1. We claim
\[
n\,e(P-v)\le s(v)e(P).\tag{5}
\]
This is a counting injection, in the opposite direction from (1).

Start with a linear extension of P−v and insert v at any one of its n possible positions, ignoring v's order constraints. Let A consist of v's strict predecessors, B of its strict successors, and D of its incomparable elements. Call A∪{v}∪B the comparable set. Because every a∈A precedes every b∈B, the comparable subsequence of the inserted list, after v is erased, consists of all of A in a fixed order followed by all of B.

Keep the occupied positions of the comparable set fixed. Within those positions alone, move v to the position just after all members of A, preserving the relative order of every other comparable member. Leave the elements of D in their original positions. The resulting list is a genuine linear extension. To see this, if v started too early, only members of A move earlier through intervening elements of D, and A is a downset: no element of D can be a predecessor of a member of A. Such movement violates no relation. If v started too late, only members of B move later, and B is an upset: no element of D can be a successor of a member of B. Within A and B the orders are unchanged, and v now lies between the two groups. Alternatively this normalization can be performed by repeated swaps of v with the next misplaced comparable element, precisely the construction checked in Lean.

Record also v's original zero-based position within the comparable subsequence. There are exactly s(v) possible recorded positions. The output extension and that position reconstruct the original list: the comparable-position mask and the two subsequences (incomparables and comparables with v erased) are unchanged; insert v at its original rank in the latter and merge according to the mask. This proves an injection from all n·e(P−v) relaxed lists into e(P)·s(v) pairs, establishing (5).

## 6. The lower factorial potential and exact extremum

Apply the same potential as in Section 2, now to the **comparability** graph H. The same summation identity gives a vertex v with
\[
\Phi(H)-\Phi(H-v)\ge\log s(v).
\]
Inductively use the lower bound on e(P−v) and (5):
\[
\begin{aligned}
e(P)&\ge\frac{n}{s(v)} e(P-v)\\
&\ge\frac{n!}{s(v)}\exp(-\Phi(H-v))\\
&\ge n!\exp(-\Phi(H)).
\end{aligned}
\]
Hence the general degree-sensitive lower bound is
\[
e(P)\ge n!\prod_{v\in P}(s(v)!)^{-1/s(v)}.\tag{6}
\]

Under the hypothesis of Conjecture 13(b),
\[
\sum_v s(v)=n+2\operatorname{comp}(P)
\le(k-r)q^2+r(q+1)^2.
\]
The same discrete supporting-line calculation (4) as used in Section 4 now shows
\[
\Phi(H)\le(k-r)\log(q!)+r\log((q+1)!).
\]
The q=0 case again has every width equal to one, this time meaning that P is an antichain. In all cases, (6) yields
\[
e(P)\ge\frac{n!}{(q!)^{k-r}((q+1)!)^r}=e(C),
\]
proving Conjecture 13(b). ∎

## 7. The exact asymptotic minimum

The finite threshold in Conjecture 13(b) is slightly stronger than the density hypothesis in 13(a), so we use the general lower bound (6) directly. Fix k≥2 and suppose that
\[
2k\operatorname{comp}(P)\le n(n-1).
\]
For M=⌊n/k⌋+2 the sum of comparable widths satisfies Σs(v)≤nM. Since δ(M)≥0, (4) gives Φ(H)≤nφ(M). Consequently
\[
e(P)^{1/n}\ge\exp(\phi(n)-\phi(M)).\tag{7}
\]

The required factorial approximation has an elementary proof. For every integer t≥1,
\[
\log t-1\le\phi(t)\le\log t-1+\frac{1+\log t}{t}.\tag{8}
\]
Indeed, the inequalities
\[
\frac{1}{t+1}\le\log(t+1)-\log t\le\frac1t
\]
follow from log x≤x−1. The factorial recurrence tφ(t)−(t−1)φ(t−1)=log t then gives both bounds in (8) by induction, starting at t=1. In particular φ(t)=log t−1+o(1). Since M/n→1/k, the right side of (7) tends to k, uniformly as a lower bound for all qualifying posets.

To upper-bound the minimum, take the disjoint chains of residues modulo k on the ground set {0,…,n−1}, with each chain ordered numerically. This is exactly the balanced chain example. The number of predecessors of vertex j is ⌊j/k⌋, so
\[
2k\,\operatorname{comp}(C)=2k\sum_{j=0}^{n-1}\lfloor j/k\rfloor
\le2\sum_{j=0}^{n-1}j=n(n-1).
\]
Thus it meets the density threshold for every n. An extension of C is determined by its sequence of chain colors, since each chain's internal order is fixed, and there are at most k^n such words. Hence f⁻(n,1/k)^{1/n}≤k. Squeezing this against (7) proves the exact limit in Conjecture 13(a). ∎

## Scope and prior work

Fishburn and Trotter, *Linear extensions of semiorders: A maximization problem* (Discrete Mathematics 103 (1992), 25–40), proved that maximal-extension posets with a fixed comparable-pair count are semiorders and solved some ranges, but not the exact balanced-block conjecture in all sizes. The 2018 source proposes the general statement above. Our targeted literature check, including the 2024 Chan–Pak survey *Linear extensions of finite posets*, did not locate an earlier general proof of Conjecture 12(b), 13(a), or 13(b). We also examined Bochkov–Petrov, *The Bounds for the Number of Linear Extensions Via Chain and Antichain Coverings* (Order 38 (2021), 323–328, DOI 10.1007/s11083-020-09542-3), whose covering bounds address different parameters. This is not a guarantee of priority.

This note resolves parts 12(b), 13(a), and 13(b). The source's printed parameter convention in part 12(a) differs from that of the balanced antichain example; we make no claim about 12(a) as written and do not exploit that discrepancy.

## Lean fidelity

The formalized finite ground set is an arbitrary `Finset V` in a type with a partial order and decidable equality/comparison. The linear-extension count is the cardinality of all permutations of those vertices with no backwards order relation. `mem_extensions` proves the list form exactly, including completeness and distinctness. The comparable count sums strict predecessors, which counts each comparable unordered pair once by its larger endpoint.

`MPIposet.lean` proves (1) by a genuine injection on finite lists, using the erased extension and the insertion position relative to the strict-predecessor count. `MPIpotential.lean` proves (2) by potential induction. `MPIbalance.lean` proves discrete concavity and (4); `MPIupper.lean` assembles the factorial inequality. `MPIcompare.lean` proves the pair-count identity and `MPIfinal.lean` checks the original threshold equivalence, including exact integral division by two.

For the lower bound, `MPIlowerCount.lean` counts the relaxed lists and encodes them injectively using the normalization established in `MPInormalize.lean`. The normalization preserves all three reconstruction invariants exactly. `MPIlowerPotential.lean` proves the abstract lower induction and the balanced bound; `MPIlowerFinal.lean` and `MPItheorem13.lean` assemble the precise finite lower theorem.

For 13(a), `MPIasymptoticCore.lean` proves (8) and convergence of the factorial ratio. `MPIasymptoticLower.lean` verifies the uniform density lower bound and proves positive extension counts. `MPIbalancedChain.lean` and `MPIchainCount.lean` explicitly construct the residue-chain order on Fin n, verify its density, and inject its extensions into k-color words of length n. `MPIasymptoticFinal.lean` defines fminus as the minimum over **all** PartialOrder instances on Fin n meeting the exact density inequality, proves it is attained and positive, and applies the squeeze theorem. The expression rootCount n m is exp(log(m)/n), the positive nth root for n>0 and m>0. The n=0 convention does not affect the limit.

The three selected theorems `MPI.conjecture_12_b_exact`, `MPI.conjecture_13_b_exact`, and `MPI.conjecture_13_a_exact` are unconditional and use only the standard Lean axioms. The standalone Challenge and Solution have byte-identical raw elaborated theorem types and model definitions.
