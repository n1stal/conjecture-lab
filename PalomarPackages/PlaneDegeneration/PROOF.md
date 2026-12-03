# Maximal matroid degenerations of finite affine and projective planes

Jaime Nistal (research direction); AI-assisted mathematical derivation and formalization with OpenAI Codex.

## Result and provenance

Emiliano Liwski, Fatemeh Mohammadi and Rémi Prébet, *Efficient Algorithms for Maximal Matroid Degenerations and Irreducible Decompositions of Circuit Varieties*, [arXiv:2504.16632v2](https://arxiv.org/html/2504.16632v2), Section 7, Conjecture 7.5, propose four families of maximal proper weak degenerations of the matroid of an affine or projective plane. Their Theorem 7.4 checked projective orders 2 and 3 and affine orders 3 and 4.

We prove the complete four-family classification for **all finite projective planes of order q≥2 and all finite affine planes of order q≥3**, without assuming Desarguesian coordinates. Moreover, the number of labelled maximal proper weak degenerations is

- projective: 3(q²+q+1)+1;
- affine: 3q²+q+1.

The dependent-hyperplane Steiner construction in the source's Definition 7.1 presupposes that a rank-three plane's blocks have size at least three. The affine plane of order two has line size two and matroid U_{3,4}; it is exceptional. The wording of Conjecture 7.5 does not explicitly restrict the affine order, so we also give the exact classification in this literal edge case: only the four coloop degenerations are maximal. Thus the result covers every finite affine and projective order and distinguishes the intended general claim from its degenerate interpretation.

We use and independently reprove a specialization of the prior projective coloring classification of Chun, Douthitt, Ge, Huynh, Kroeker and Nelson, [arXiv:2505.13781v3](https://arxiv.org/html/2505.13781v3), Lemma 5.7 and Theorem 6.9. Related earlier Desarguesian results are due to Carter and Vogt, [PNAS 77 (1980), 3756–3757](https://doi.org/10.1073/pnas.77.7.3756), and Hales and Straus, [Pacific J. Math. 99 (1982)](https://msp.org/pjm/1982/99-1/pjm-v99-n1-p03-s.pdf). In fact Kristóf Bérczi, Tamás Schwarcz and Yutaro Yamaguchi, [List coloring of two matroids through reduction to partition matroids, arXiv:1911.10485v2 (2020), Theorem 3.7](https://arxiv.org/html/1911.10485v2#S3.SS3), prove precisely the needed no-rainbow classification for every finite projective plane, without a Desarguesian hypothesis. We thank Fatemeh Mohammadi for pointing to that reference. The projective coloring theorem itself is prior art. Below we give the needed affine extension entirely from finite incidence axioms, and combine it with actual matroid rank and closure arguments to obtain the proposed degeneration classification. Searches of the exact conjecture number, paper title, and later work did not locate a previous full resolution.

## 1. The four degenerations

Let E be the points of the original finite incidence plane and M its rank-three matroid. A set is independent in M iff it has size at most two, or it has size three and is noncollinear. The ground is fixed.

For matroids N,K on E, write N≤K if every independent set of N is independent in K. This is the source's reverse dependency order. A maximal proper degeneration of M is an N<M that is not strictly smaller than another K<M.

The source's four tags have the following exact independence descriptions.

1. U_{2,E}: all sets of size at most two.
2. M(i) for i∈E: the original independent sets avoiding i (i is made a loop).
3. M_b for each original line b: at most two points from b and at most one from E−b. This is the direct sum of the uniform rank-two matroid on b and one parallel class on its complement.
4. M_i for i∈E: i is a coloop. Outside i, the parallel classes are the punctured original lines through i; at most two of these classes may contribute a chosen point, with at most one chosen point per class.

These are genuine matroids: the first three descriptions are standard finite independence systems of uniform, loop-extended restriction, or direct-sum type. The fourth is the direct sum of a singleton rank-one matroid and the rank-two truncation of the pencil partition matroid. They satisfy the basis augmentation axiom directly. They all lie below M: for the line tag any independent triple comprises two points of b and one outside, hence noncollinear; for the coloop tag a triple comprises i and two distinct pencil classes, hence is noncollinear. The other two cases are immediate.

We prove that every proper N≤M is dominated by one of these four types, and that the types are distinct, proper and pairwise incomparable.

## 2. Three-colorings of projective planes

We first establish a geometric tool. Suppose a finite projective plane is colored with three colors, all used, and no line contains all three. Then either a color class is a singleton, or one color class is exactly the complement of an original line.

Here is our self-contained reproof of the nonempty-color case of Bérczi–Schwarcz–Yamaguchi, Theorem 3.7; it is used as a lemma, not claimed as new. Write m=q+1 for the line size. No line can be monochromatic: joining two points of the other colors would meet it at a point of the first color, giving a rainbow triple.

Suppose for contradiction that every line contains exactly two colors, at least twice each. All three pairs of colors occur on lines. Consider L with colors i,j and L' with colors i,k. The two lines meet at a point of color i. Choose a j-point f∈L and k-point f'∈L'. The line through f and f' has colors j,k and thus another j-point g. It lies outside both L and L'. Perspective projection from g is a bijection L→L'. A point of color i projects to color i: the image lies in {i,k}, but a color-i source, a color-j center and a color-k image would be rainbow. Hence L has at most as many i-points as L'. Reversing the construction gives the opposite inequality.

Comparing through either other pair type, every line containing color i has the same number n_i of i-points. Its two color counts sum to m. Thus n_1+n_2=n_1+n_3=n_2+n_3=m, and all n_i=m/2. A point of color i is incident with m lines partitioning the other points, so each color class has size 1+m(m/2−1). Three such classes would total 3+3m²/2−3m, strictly more than the actual m²−m+1 because their difference is (m−2)²/2>0. This contradiction shows that some line has one red point x, all its other points green, and no blue point.

If x is the only red point, we have a singleton. Otherwise choose a second red point r. Every line joining r to a blue point must meet the indicated line at x, since a green intersection would be rainbow. Therefore every blue point is on line xr. Conversely, fixing any blue point on xr shows every red point lies on xr. That line contains both red and blue and thus cannot contain green; all the remaining points are green. The claimed classification follows.

## 3. Affine colorings extend to the projective completion

Let the visible affine points be the complement of an infinity line in the projective completion. A direction corresponds to one point of the infinity line; its affine lines are pairwise disjoint and partition the visible points. Lines of distinct directions meet in exactly one visible point.

For each direction, a color is admissible at its infinity point precisely if every bichromatic affine line of that direction contains it. We show that every direction has an admissible color, and that these can be chosen using at most two colors overall.

**No direction has all three bichromatic types.** Assume three parallel lines L1,L2,L3 have respective color palettes AB, AC, BC. Let S be the A-points of L1, and T the A-points of L2. Both are nonempty proper subsets. For any z∈L3, projection from z gives a bijection f_z:L1→L2. The intersecting point is visible because the projection lines are not parallel to L1 or L2.

If z is B-colored, a source in S cannot project to a C-point, so f_z(S)⊆T. If z is C-colored, a B-point of L1 cannot project to an A-point, so T⊆f_z(S). As both colors occur on L3, cardinalities give |S|=|T|. Hence for every z∈L3, f_z(S)=T. Choose x∈S and y∈L2−T. Their joining line intersects L3 in a visible z with f_z(x)=y, a contradiction.

Thus the intersection of all bichromatic palettes in a direction is nonempty. A singleton admissible palette occurs only when two distinct bichromatic types sharing that color both occur.

**Three different directions cannot force three different colors.** Suppose directions d_A,d_B,d_C have singleton admissible colors A,B,C respectively. In d_A, every line lacks B or C and both types AB and AC occur. In d_B every line lacks A or C and both AB and BC occur. Regard the d_A lines as rows, d_B lines as columns.

Rows containing B form R_B and those containing C form R_C; the other rows would be entirely A. Columns containing A form C_A and those containing C form C_C; any others would be entirely B. All four named classes are nonempty since the indicated bichromatic types occur. An entirely A row cannot meet a C_C column, which lacks A, so no such row exists. Similarly an entirely B column cannot meet an R_C row. Consequently the two row and two column families partition all rows and columns.

The intersections R_C×C_A are A-points, and R_B×C_C are B-points. Each line L of direction d_C meets each row and column exactly once. Write x(L) for its number of R_C×C_A intersections and y(L) for its number of R_B×C_C intersections. Subtracting the count of R_C×C_C points from the two corresponding counts yields

x(L)−y(L)=|R_C|−|C_C|.

No d_C line can contain both A and B. If the right-hand side is positive, every d_C line contains an A-point, contradicting the existence of a B-point. If negative, the argument is reversed. If zero, the d_C line through an A-point of R_C×C_A also has a B-point of R_B×C_C, again contradictory.

It follows that the forced singleton admissible colors use at most two colors. Choose a two-color set containing them. Every other admissible palette has at least two of the three colors and so meets that chosen set. Color each infinity point with an admissible color in the chosen set. The infinity line itself uses at most two colors, and every other projective line remains nonrainbow. Applying Section 2 to this completion gives the same singleton-or-line-complement classification for the original affine coloring: a singleton at infinity would remove that color from all visible points, and a distinguished line equal to infinity would make all visible points monochromatic. Both contradict use of all three colors.

We will use this coloring classification for either plane, in precisely the form proved above.

## 4. Incidence connectivity and closure

Two elementary incidence facts hold in the projective plane and in the affine plane of order at least three.

**Exterior pencil connectivity.** Fix distinct x,y on an original line b. On E−b, join two points by an edge when they lie with x on a line or with y on a line. This graph is connected. For u,v outside b, the lines xu and yv meet at a point w outside b unless they are affine parallel; in the former case u,w,v is a path. In the parallel case choose a third point u' on yu distinct from y,u (line size at least three). It is outside b and not on xu. Thus xu' is not the parallel line xu and meets yv outside b. Joining u to u' along yu and then using this intersection gives a path to v.

**Noncollinear closure.** A set S of points containing a noncollinear triple a,b,c and containing every visible line through any two of its points is all E. Indeed S contains line ab. In the projective plane every join from c meets ab. In the affine plane the joins cover all points except possibly the line through c parallel to ab. Choose a point w on ac distinct from a,c. The join from w to each remaining point of that parallel line meets ab at a visible point and hence belongs to S as well.

## 5. Rank-three degenerations

Let N<M be any proper weak degeneration, no representability assumption. If N has a loop i then N≤M(i). If it has no three-element independent set then N≤U_{2,E}. Otherwise it is loopless rank three.

If N is simple, every pair of distinct points is independent. Because N<M there is an original independent triple that is dependent in N. All three points belong to a rank-two N-flat F. For any two distinct points of F, their original line is contained in F: that line has rank at most two in N and the pair is independent in N. Thus F is closed under visible line joins. By noncollinear closure, F=E, contradicting rank three. A proper loopless rank-three degeneration therefore has a parallel class P of at least two points.

For a point x outside P, let F_x be the rank-two N-flat spanned by P and x, and G_x=F_x−P. Rank-two flats through P meet exactly in P, so the distinct nonempty groups G_x partition E−P. There are at least two groups since N has rank three.

Color E by the partition into P, G_x, E−F_x, assigning one different color to each of these three sets. All are nonempty. Any triple of different colors is independent in N: the first two points span F_x, the third is outside it. Thus no original line contains such a triple.

The classification in Sections 2 and 3 applies to every x. Since P has at least two points, it gives one of five alternatives: P is a line-complement; G_x is a singleton; E−F_x is a singleton; G_x is a line-complement; or F_x is an original line (when E−F_x is a line-complement). We show that all possibilities force one of the prescribed degenerations.

- **P is E−b for an original line b.** Then N≤M_b: an independent set can contain at most one point of P and at most two points of b.
- **E−F_x={i}.** Then N≤M_i: every independent set outside i has at most two points, and any two distinct points of a punctured original line through i must be parallel in N. Otherwise their rank-two closure would be F_x and, because they share the original line with i, would contain i, a contradiction.
- **G_x=E−b for an original b.** The nonempty set H=E−F_x is contained in b. If H is a singleton the previous case applies. Otherwise take distinct a,c∈H. Any two distinct points outside b on an original line through a must be parallel in N: they belong to F_x, so if independent their closure is F_x, but their original line also contains a∉F_x. The same applies to c. By exterior pencil connectivity, all points of E−b are parallel in N (parallelity is an equivalence relation in a loopless matroid). Hence N≤M_b.
- **Two distinct singleton groups G_x={x}, G_y={y}.** Their original join b is disjoint from P. Indeed for any p∈P, the points p,x,y are independent in N, so noncollinear in M. Every exterior point on a line through x and p belongs to F_x, and since that group has only x, each such exterior point is in P. Similarly, lines through y preserve P off b. The exterior pencil graph is connected and P is a nonempty subset closed under its edges; hence P=E−b, giving the first case.

If none of those alternatives has happened, each group is either a singleton or its flat F_x is an original line. There is at most one singleton group by the fourth case. There is also at most one flat of the latter type, since two original lines containing the two distinct points of P must coincide. Rank three gives at least two groups. Thus there is exactly one singleton group and one original-line flat F_y, whose complement is that singleton. This is the second case. The domination claim is proved.

## 6. Maximality, distinctness and counting

The four families are pairwise incomparable, which can be seen by the following witnesses.

- A loop degeneration M(i) has exactly the loop i, all other pairs independent, and a noncollinear triple avoiding i. It is not below a different loop degeneration (test the other's singleton), a line or coloop degeneration (test a parallel pair of that candidate avoiding i), or U2 (test the independent triple). Conversely the loopless candidates are not below M(i).
- For i≠j, M_i has a basis containing i and avoiding j: choose two other points on distinct pencil lines through i. It is not below M_j, in which every basis contains j.
- M_i is not below M_b: choose an independent pair in E−b, using i if i is outside b, or points on distinct pencil lines through i otherwise. M_b has a basis avoiding any specified i, so is not below M_i.
- For distinct b,c, take x∈b−c and y outside b∪c (such points exist from the plane order counts). Their pair is independent in M_b but parallel in M_c.
- U2 has every pair independent, unlike each line and coloop tag, and has no loops. Conversely the other candidates all have rank-three bases.

The required choices exist uniformly since the visible line size is at least three and the plane has more than twice that many points. This also exhibits every candidate as strictly below M. Since each proper degeneration is dominated by a candidate and the candidates form an antichain, they are exactly the maximal proper degenerations.

The labelled count is one uniform tag, one loop and one coloop tag per point, and one line tag per line. The distinctness argument gives a bijection with actual maximal matroids, not merely a surjection or count up to isomorphism. Projective incidence double-counting gives n=q²+q+1 points and n lines, hence 3n+1. In the affine slice there are q² points and q(q+1) lines, hence 3q²+q+1.

## 7. The order-two affine plane

Deleting an infinity line from a projective plane of order two leaves four points and affine lines of size two, so the incidence matroid is U_{3,4}. Each proper weak degeneration must miss at least one original independent triple. If the missing triple is E−{i}, all its independent sets are contained in the coloop degeneration M_i, which retains every independent set of U3,4 except this triple. The four such matroids are incomparable, and each is maximal. Therefore these, and only these, are the four maximal proper degenerations in the order-two affine case.

## 8. Lean verification and fidelity

The formalization uses actual Mathlib Matroid objects on the finite visible ground. The projective incidence structure records the standard order counts and unique line-through-pair/intersection axioms. The affine model is exactly the source's projective-completion deletion description. CandidateExist constructs the incidence matroid and all four candidate families by proving their actual finite independence axioms. Geometry and GeometryPaths prove visible incidence and connectivity. ProjColor and the AffineGeometry/AffineParallel/AffineGrid/AffineColor/AffineColorShape modules prove the complete coloring bridge. MatroidBridge, Flag, Config and Parallel prove the rank-three domination via actual closure; SimpleDegeneration handles simple N, Dominators handles the candidate bounds, CandidateOrder the exact directed incomparability witnesses, Dominance the actual weak-order iff. SmallAffine and CandidateCount supply the exact exceptional classification and labelled counts.

Selected Lean theorems:
- PlaneDeg.liwski_mohammadi_prebet_conjecture_7_5
- PlaneDeg.liwski_mohammadi_prebet_affine_order_two

Both quantify over every actual Matroid on the relevant finite ground and assert actual witness existence. Both depend only on the standard axioms propext, Classical.choice and Quot.sound. No computational cutoff on q or representability assumption is imposed.
