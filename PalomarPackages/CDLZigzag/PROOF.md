# A zigzag counterexample to the Clemen–Dumitrescu–Liu classification (Problem 5.2)

Source: Felix Christian Clemen, Adrian Dumitrescu, and Dingyuan Liu, “On multiplicities of interpoint distances,” *Acta Mathematica Academiae Scientiarum Hungaricae* 177 (2025), 231–245, [arXiv:2505.04283v5, Problem 5.2](https://arxiv.org/html/2505.04283v5#S5). The first question in Problem 5.2 asks whether, for all sufficiently large n, every n-point set with distance multiplicity profile exactly (n−1,n−2,…,1) is one of the three families in their Figure 3: equally spaced on a line, equally spaced on a circular arc, or equally spaced on an arc together with the circle's center. Their Observation 5.1 had already supplied the third family as a counterexample to original Erdős #958. Their Proposition 5.3 answers Problem 5.2's *second* question, concerning distinct multiplicities without the exact profile. Our result concerns the explicitly stronger first question, not a new solution of Erdős #958 or the already-settled second question.

**Theorem.** For every integer n≥6, the point set
\[
X_n=\{(i,i\bmod 2): i=0,1,\dots,n-1\}\subset \mathbb R^2
\]
determines precisely n−1 distinct positive distances whose multiplicities are n−1,n−2,…,1. Yet it lies on no line and is not contained in any circle together with even one arbitrary exceptional point.

**Proof.** For 0≤i<k<n, put j=k−i. The horizontal difference is j. If j is even, the two vertical coordinates are equal, and if j is odd, they differ by one. Hence their squared Euclidean distance is
\[
D_j=j^2+(j\bmod 2).
\]
These squared distances are strictly increasing for positive integer j, since
\[
D_{j+1}-D_j=2j+1+((j+1)\bmod 2)-(j\bmod 2)\ge2j>0.
\]
Every j from 1 to n−1 occurs exactly n−j times among the unordered index pairs, namely (i,i+j), i=0,…,n−1−j. Consequently each distance occurs with multiplicity n−j, with no collision between different j, proving the asserted exact profile.

The three points (0,0), (2,0), (1,1) are not collinear. There are at least three points on each of the distinct parallel lines y=0 and y=1 once n≥6. A circle intersects a fixed straight line in at most two points. Therefore each of those two rows contains a point outside the circle. These two points are distinct and cannot both be removed as one exceptional point. This excludes even any circle plus arbitrary extra point, hence excludes all three families in Figure 3. The counterexamples exist for every n≥6, so no sufficiently-large threshold salvages the first classification. ∎

**Idea.** This zigzag is the orbit of (0,0) under the glide reflection (x,y)↦(x+1,1−y). Every distance is a function of the index gap, and those functions have no collisions. The example is closely related to the two-row configurations in CDL Proposition 5.3, but changes the row spacing to avoid the multiplicity collision their triangular lattice introduces. Credit CDL for both prior context and the exact stronger question.

**Formal verification.** Lean 4.36.0, Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Strict builds of `ZigzagProof.lean` and `Solution.lean` passed. The solution uses independently elaborated Challenge definitions with matching Lean ASTs. Main endpoints `CDLZigzag.all_n_counterexample` for every n≥6 in `Fin n → EuclideanSpace ℝ (Fin 2)` with exact distinct-distance cardinality n−1 and image of frequency equal to `Finset.Icc 1 (n−1)`; and `CDLZigzag.source_problem_5_2_false` the negated eventual classification by the three explicit equal-step families; the proof internally refutes the broader line/circle-plus-point classification. Both use only [propext, Classical.choice, Quot.sound]. Every unordered pair is represented once by its smaller index; the point map is injective, so this gives the literal finite-set multiplicity. `ConfigLine` is any nontrivial affine equation; `ConfigCirclePlusPoint` permits arbitrary real radius and arbitrary extra point (not necessarily the center). No unverified geometric premise or finite-only computation.

**Prior-art checks.** Source v5 still prints first part as a question. Web searches (“Problem 5.2” + exact article/author names + “two parallel lines”, “zigzag”, “glide reflection”), GitHub searches for arXiv identifier and exact phrases, Palomar/LeftToSolve searches returned CDL's earlier #958 solution and prior formalizations thereof, not the strengthened Problem 5.2. The prior #958 Palomar entry PALOMAR-2026-10-05-000004 is explicitly the circle-and-center construction; never claim this older Erdős problem as newly solved. Target is solely the authors’ Problem 5.2 first question. This is a literature search, not a guarantee of novelty.
