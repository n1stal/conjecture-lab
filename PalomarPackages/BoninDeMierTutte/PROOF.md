# A no-mixed-pair lattice path matroid need not be Tutte unique

## Source question

In the lecture *Cyclic flats of matroids: an overview and new applications*, Joseph E. Bonin explicitly asks at slide 24 whether lattice path matroids with no mixed pairs are Tutte unique.
https://bpb-us-e1.wpmucdn.com/blogs.gwu.edu/dist/3/152/files/2025/02/Eindhoven.pdf#page=24

The terminology and surrounding theorem are in Joseph E. Bonin and Anna de Mier, *A Construction that Preserves the Configuration of a Matroid, with Applications to Lattice Path Matroids*, Electronic Journal of Combinatorics 33(1) (2026), #P1.11, DOI 10.37236/14238, arXiv:2506.06109v2, §4, Corollary 4.2 and the subsequent classification.
https://www.combinatorics.org/ojs/index.php/eljc/article/view/v33i1p11

This source establishes configuration uniqueness for the no-mixed-pair class; the slide asks whether the stronger Tutte-uniqueness property holds. We answer the latter question negatively. We do not dispute the configuration uniqueness theorem.

## Witness

Take two lattice path matroids on the ground set {1,...,10}, each of rank 4. Their lower and upper paths (E = east, N = north) are:

| Matroid | Lower P | Upper Q |
|---|---|---|
| M | EENEEENNEN | NNEENNEEEE |
| N | EENEENENEN | NNENEENEEE |

Both pairs start at (0,0), end at (6,4), and never meet at any internal vertex. For M the upper-path east-north corner is (2,2), and lower-path north-east corners are (2,1), (5,3). A mixed pair requires strictly smaller first coordinate and strictly greater second coordinate of the upper corner than the lower corner. Neither comparison is mixed. Thus M lies in the exact no-mixed-pair class. N is not required to be in that class.

For a path P and prefix length k define h_P(k) as its number of north steps in the first k positions. The bases of the lattice path matroid are exactly the four-element subsets B satisfying

$$
h_P(k)\le h_B(k)\le h_Q(k),\qquad 0\le k\le10.
$$

Here h_B(k) counts B within the first k ground elements. This is the exact path-between-the-boundaries basis model, as in the source.

## Actual matroid axioms

The basis family is nonempty, as the lower path itself is in the family. The following general argument proves exchange for all valid path presentations.

Let A,B be bases and e in A but not B. Write d(k)=h_A(k)-h_B(k). In 1-based coordinates, crossing position e increases d by one. If d(e-1) is nonnegative, then d(e)>0. Since d(10)=0, choose the first later position f where d becomes nonpositive. At that position d decreases, so f belongs to B but not A. On prefixes e through f-1, d is positive. Replacing e by f decreases h_A by one precisely on those prefixes, preserving both original path bounds because h_A was at least one above h_B. If d(e-1)<0, choose the last position f before e at which d crosses from nonnegative to strictly negative; f belongs to B but not A. Replacing e by f increases h_A on prefixes f through e-1, where h_A lies strictly below h_B. Again the path bounds remain true. Cardinality is unchanged. Thus basis exchange holds.

Lean implements this argument in PathExchange.lean, then builds both actual Mathlib Matroids with the basis axioms. No large enumeration is needed to establish that they really are matroids.

## Exact rank computation

For any subset S the rank is max_B |S intersect B|, where B ranges over the bases. (Every independent set extends to a base.) The following cut tables give a compact formula for both rank functions. An ordered pair (Z,r) means the upper bound r+|S minus Z|. The actual ranks are minima over their respective listed bounds, including |S|.

| Z for M | r |
|---|---:|
| empty | 0 |
| {1,2,3,4} | 2 |
| {9,10} | 1 |
| {1,2,3,4,9,10} | 3 |
| {4,5,6,7,8,9,10} | 3 |
| ground | 4 |

| Z for N | r |
|---|---:|
| empty | 0 |
| {1,2,3} | 2 |
| {4,5,6} | 2 |
| {1,2,3,4,5,6} | 3 |
| {9,10} | 1 |
| {1,2,3,9,10} | 3 |
| {7,8,9,10} | 2 |
| {4,5,6,7,8,9,10} | 3 |
| ground | 4 |

Every base satisfies |B intersect Z| <= r for each cut. Consequently |S intersect B| <= r+|S minus Z|. Conversely there is an explicit basis witness attaining the minimum for every subset S. This is certified by the finite tables in RankCertificate.lean and Blocks0--3.lean. The generator verify_math.py independently gives the ranks directly from the path bases, without invoking either cut formula.

## Equal Tutte polynomials

For both matroids the exact number of subsets of size a and rank r is the following common table (columns r=0,..,4):

| a | 0 | 1 | 2 | 3 | 4 |
|---:|---:|---:|---:|---:|---:|
|0|1|0|0|0|0|
|1|0|10|0|0|0|
|2|0|1|44|0|0|
|3|0|0|12|108|0|
|4|0|0|1|77|132|
|5|0|0|0|31|221|
|6|0|0|0|8|202|
|7|0|0|0|1|119|
|8|0|0|0|0|45|
|9|0|0|0|0|10|
|10|0|0|0|0|1|

The Tutte polynomial is the rank-generating expression

$$
T_M(x,y)=\sum_{S\subseteq E}(x-1)^{4-r_M(S)}(y-1)^{|S|-r_M(S)}.
$$

The equal rank-count tables therefore give equality of the two Tutte polynomials. Explicit expansion (also derivable from the table) is

$$
\begin{aligned}
T_M(x,y)=T_N(x,y)={}&x^4+x^3y+5x^3+x^2y^2+7x^2y+12x^2\\
&+xy^4+4xy^3+11xy^2+18xy+12x\\
&+y^6+4y^5+9y^4+15y^3+18y^2+12y.
\end{aligned}
$$

The Lean proof does not rely on an unverified numeric computation: the finite certificates exhibit a permutation of all 1024 subsets preserving cardinality and transporting M-rank to N-rank. Both inverse identities and rank preservation are checked by the Lean kernel. Then equality of literal bivariate polynomials follows from reindexing the sum.

## Not isomorphic

N has a three-element rank-2 flat {1,2,3}, every pair of which is independent. M has no such flat. The only three-element rank-2 flats in M are {i,9,10} for i=1,...,8 (and {9,10} is a parallel pair of rank 1). These facts follow directly from the above rank functions; the exact distinguishing property, not merely the difference in cyclic-flat tables, is kernel-checked.

An independence-preserving bijection of ground elements must preserve all ranks and thus this flat property. Hence the matroids are nonisomorphic. This proves the full negative answer, by two finite witnesses, rather than a numerical partial case.

## Source-model fidelity

The selected Lean declaration is BoninTutte.bonin_de_mier_tutte_uniqueness_false. Paths are finite sets of north-step positions, zero-based in code. The condition connectedPaths is equality of path endpoint ranks and strict lower-versus-upper height at all internal prefix lengths, i.e. the two paths meet only at endpoints (the exact source's connected path convention). The noMixed predicate reproduces the two strict corner-coordinate inequalities from §4. The two Matroid objects are actual Mathlib matroids, not hypothetical rank functions. isPathMatroid identifies their exact base families. tuttePolynomial is an actual symbolic MvPolynomial over integers in two variables, and isoRanks uses an actual ground-set equivalence preserving all independent subsets.

The finite certificate checks use kernel decide only, partitioned into 32 small blocks. They neither use native_decide nor unproved computational assumptions. Source code includes the general path exchange and exact rank bridge for the actual matroids.

## Prior work

Exact-name and adjacent-literature searches on Dec. 2, 2026 covered the open slide's wording, no-mixed-pair and fundamental lattice path Matroids, equivalent Tutte uniqueness, the literal witness paths, arXiv, MathOverflow, Project Diderot and AI formal-math archives. No earlier resolution of this precise question was found. The 2026 Bonin--de Mier article's examples of Tutte-equivalent lattice path matroids with mixed pairs, and examples of configuration-unique non-lattice-path matroids with mates, are distinct from the present no-mixed witness. We do not claim exhaustive priority or minimal witness size. No author endorsement or human review is claimed. Jaime Nistal directed the research; AI agents derived the witness and produced its formally checked proof.
