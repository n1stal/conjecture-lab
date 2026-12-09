# Six integer points refute the planar MST-ratio conjecture

**Jaime Nistal · Conjecture Lab · AI-assisted research with OpenAI Codex**  
**Released 9 December 2026.** Mathematical proof and certificate independently audited twice; novelty is provisional, not externally peer reviewed. Native Lean verification is pending.

## Original scope and novelty

Adrian Dumitrescu, János Pach, Géza Tóth, *Two trees are better than one*, arXiv:2312.09916v2 (December 31, 2023), p.1 lines34–38, Conjecture 1, asks that for every finite planar set P with n≥6 distinct points,
  γ(P) = max_{P=R disjoint-union B, R,B≠∅} (w(R)+w(B))/w(P) > 1,
where w is the length of a Euclidean minimum spanning tree and singleton length is zero. Exact primary PDF https://arxiv.org/pdf/2312.09916v2 . The article is published in SIAM J. Discrete Math. 39(3), 1883–1893 (2025), DOI https://doi.org/10.1137/24M1685365 ; publisher abstract retains n≥12 unconditional theorem, but publisher full text is restricted and exact conjecture wording is sourced to the public author's arXiv v2. The source's Proposition2 supplies only weaker (n−2)/(n−1) bound, and Theorem3 confirms Conjecture1 when n≥12 by disjoint nearest-neighbor radius disks. It gives examples n≤5 but explicitly no larger counterexamples. The present strict six-point counterexample disproves the universal statement, not merely a subcase.

Targeted current searches December 9, 2026: exact title and conjecture, author+MST+six points+counterexample, aiXiv, Conjectures.io, Palomar, Hexagon, MathDB (https://mathdb.com/p/361172/the-six-point-mst-ratio-conjecture-for-planar-point-sets still labels open), Edelsbrunner et al. related work. Jabal Ameli–Motiei–Saghafian arXiv:2409.11079 studies geometric MST-ratio complexity, bipartite coloring approximation and expected ratios, not this strict six-point threshold; its subunit average examples do NOT establish subunit maximum. No direct existing refutation found, priority provisional. No claim about whether seven or more points suffice.

## 1. Witness and exact distance order

Let points indexed 0 through 5 be
  (0,0), (-2,0), (-1,-4), (2,2), (5,-3), (-1,3).

The 15 squared distances, in sorted nondecreasing order (ties lexicographic), are tuples (i,j,q):
  (0,1,4), (0,3,8), (0,5,10), (1,5,10), (3,5,10),
  (0,2,17), (1,2,17), (1,3,20), (0,4,34), (3,4,34),
  (2,4,37), (2,3,45), (2,5,49), (1,4,58), (4,5,72).
All are exact integer squared Euclidean distances of six distinct actual points; their positive square roots are the ordinary edge lengths.

For a nonempty bitmask m in 1..63, take subset of indices whose j-th bit is 1, and run Kruskal's classical greedy MST algorithm on the induced complete graph, scanning the displayed sorted order, adding an edge exactly when its endpoints belong to different current connected components. Since sqrt is strictly increasing, no approximate distances enter edge ordering. The multiset Q_m of accepted squared lengths gives exactly w(P_m)=sum_{q in Q_m} sqrt(q). This follows from the ordinary cut/cycle exchange argument for Kruskal; tie order is immaterial. Specifically Q_63=(4,8,10,17,34). Its length is 2+sqrt(8)+sqrt(10)+sqrt(17)+sqrt(34).

## 2. Exhaustive 31 partitions by pure integer inequalities

Choose the representative part m not containing point5; because exactly one part lacks point5, this is a bijection between unordered nontrivial bipartitions and masks 1..31. The other part is 63−m.

For each q listed above, let L_q=floor(10000 sqrt(q)), U_q=ceil(10000 sqrt(q)). The exact integer endpoints are
 q | L_q | U_q
 4 | 20000 | 20000
 8 | 28284 | 28285
 10 | 31622 | 31623
 17 | 41231 | 41232
 20 | 44721 | 44722
 34 | 58309 | 58310
 37 | 60827 | 60828
 45 | 67082 | 67083
 49 | 70000 | 70000
 58 | 76157 | 76158
 72 | 84852 | 84853
Each can be certified by L_q²≤10^8 q≤U_q², and, for irrational lengths, U_q=L_q+1 and strict inequalities. These inequalities, rather than floating-point evaluation, are the exact certificate. The lower bound for 10000 w(P) is L_4+L_8+L_10+L_17+L_34=179446.

The following entire table lists Kruskal squared lengths for the two nonempty parts and the sum of the four upper bounds U_q. Empty brackets denote a singleton. The final column always bounds 10000(w(R)+w(B)) ABOVE.

 m | Q_m | Q_{63−m} | upper
 1 | [] | [10,10,17,34] | 162788
 2 | [] | [8,10,17,34] | 159450
 3 | [4] | [10,34,37] | 170761
 4 | [] | [4,8,10,34] | 138218
 5 | [17] | [10,10,34] | 162788
 6 | [17] | [8,10,34] | 159450
 7 | [4,17] | [10,34] | 151165
 8 | [] | [4,10,17,34] | 151165
 9 | [8] | [10,17,37] | 161968
10 | [20] | [10,17,34] | 175887
11 | [4,8] | [37,49] | 179113
12 | [45] | [4,10,34] | 177016
13 | [8,17] | [10,58] | 177298
14 | [17,20] | [10,34] | 175887
15 | [4,8,17] | [72] | 174370
16 | [] | [4,8,10,17] | 121140
17 | [34] | [10,10,17] | 162788
18 | [58] | [8,10,17] | 177298
19 | [4,34] | [10,45] | 177016
20 | [37] | [4,8,10] | 140736
21 | [17,34] | [10,10] | 162788
22 | [17,37] | [8,10] | 161968
23 | [4,17,34] | [10] | 151165
24 | [34] | [4,10,17] | 151165
25 | [8,34] | [10,17] | 159450
26 | [20,34] | [10,17] | 175887
27 | [4,8,34] | [49] | 176595
28 | [34,37] | [4,10] | 170761
29 | [8,17,34] | [10] | 159450
30 | [17,20,34] | [10] | 175887
31 | [4,8,17,34] | [] | 147827

Every entry of the final column is at most 179113, strictly below the exact guaranteed lower bound 179446 for the full minimum tree. Consequently
  γ(P) ≤ 179113/179446 < 1.
This alone conclusively disproves the original conjecture. The interval margin is 333/10000 in absolute length, not a tolerance or floating comparison. Indeed the maximizing unordered partition is m=11 (indices {0,1,3} versus {2,4,5}): its exact numerator 9+sqrt(8)+sqrt(37) is at least 179111/10000, greater than every other row's upper bound (next maximum177298). Thus exact γ(P) is
  (9+sqrt(8)+sqrt(37))/(2+sqrt(8)+sqrt(10)+sqrt(17)+sqrt(34)),
approximately 0.998129. The singleton and every 2+4 and 3+3 partition are covered.

The strict open inequality also yields an open set of counterexample configurations: for fixed labels, each tree weight is continuous in coordinates, the minimum over finitely many labeled trees is continuous, and the maximum over finitely many partitions is continuous, with denominator strictly positive nearby. By an arbitrarily small perturbation one can additionally choose all distances distinct or no three collinear if desired (such conditions are not hypotheses of Conjecture1). No assertion about optimal counterexample shape or threshold n≥7 is made.

An exact standalone BigInt verifier (no floating arithmetic or dependencies) is provided at [certificate.js](certificate.js). Native Lean verification is pending.

No claim is made about a corrected threshold starting at seven points. Two independent mathematical and exact arithmetic audits passed, including the original scope and every partition.