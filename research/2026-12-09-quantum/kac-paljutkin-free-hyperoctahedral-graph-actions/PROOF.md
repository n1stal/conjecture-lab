# Every graph admitting a faithful Kac–Paljutkin action admits a faithful free hyperoctahedral H₂⁺ action

**Jaime Nistal · Conjecture Lab · AI-assisted research with OpenAI Codex**  
**Released 9 December 2026.** Mathematical proof independently reviewed by two AI research reviewers; priority and correctness remain subject to external academic review. Native Lean verification is pending.

## Original question, scope, and priority

Teodor Banica and J. P. McCarthy, *The Frucht property in the quantum group setting*, arXiv:2106.04999v3 (20 October 2021), Glasgow Mathematical Journal 64 (2022), 603–633, DOI 10.1017/S0017089521000380. The primary complete source is https://arxiv.org/html/2106.04999v3 ; §8, lines 1296–1309, printed PDF p.39 (https://arxiv.org/pdf/2106.04999v3, page index 38, lines 2377–2389). They draw an explicit ten-vertex graph X formed from their three blocks u^G0,w,x and ask whether H₂⁺ acts on it, or whether it refutes the implication G₀↷X ⇒ H₂⁺↷X. Their Proposition 8.2 proved this for actions containing only u^G0, x, and trivial blocks; they were unable to replace w,y,z by transitive magic representations with the same orbitals.

**Full affirmative answer, stronger than the drawn example:** For every finite simple graph X, if the Kac–Paljutkin quantum group G₀ admits a faithful quantum permutation action on X, then H₂⁺ admits a faithful quantum permutation action on X. The new action need not preserve each old orbit as a transitive orbit: w splits into two orbits, y becomes trivial. This is the precise distinction that allows the theorem. We prove an inclusion H₂⁺⊂Qut(X) as an actual compact quantum group, not merely a matrix with noncommuting entries. We do **not** claim that it extends a prescribed embedding G₀⊂Qut(X) through H₂⁺ or preserves the original magic representation on restriction. The stronger *compatible fixed-embedding chain* discussed in the surrounding section is a different question; the literal graph-action existence and abstract implication asked on p.39 are completely answered.

The source's Proposition 7.1 classifies all transitive magic corepresentations of G₀ as u^G0,w,x,y,z,1, and says u^G0 must occur in a faithful action. Its Theorem 7.12 constructs explicit ordinary D₄ automorphisms in every such graph. We use exactly those published automorphisms and the standard sudoku presentation of H₂⁺, but lift their partial involutions quantumly. No claim is made of novelty for either prior theorem or general magic matrices. Expanded exact title/author/question/abstract implication searches and indexed Conjectures.io, Hexagon, Palomar, LTS, Delphi, TrureTuring, EvidencePress, EulerSolve, IsItSolved found no later answer; LAIF arXiv:2612.01141v1 has no Kac hit. The precise full action implication appears still stated as open in the primary source. Priority remains provisional, especially because the proof exploits the source's already-known D₄ symmetry rather than new classification.

## 1. Actual ordinary permutations supplied by the source

By Proposition 7.1 (primary HTML lines 919–925), relabel X so its faithful G₀ magic matrix is a direct sum of repeats of the six listed blocks:
* type U: u^G0 on vertices 1,2,3,4 within a block;
* type W: w on four vertices;
* types X,Y,Z: x,y,z on two vertices each;
* type T: the singleton trivial action.
At least one U block occurs.

For each (b₁,b₂,b₃)∈{0,1}³ the source's Theorem 7.12, specifically formulas (17)–(21), HTML lines 1134–1148 and orbital proof lines 1167–1229, gives the following **actual ordinary graph automorphism** σ_b. On every block, in its local numbering:
* U: (34)^b₃ (12)^b₂ s^b₁, with s=(14)(23); apply rightmost permutation first;
* W: ((13)(24))^b₁;
* X and Z: (12)^b₁;
* Y and T: identity.

This is a single permutation of the entire graph with the same b parameters on all blocks. We use formulas (17)–(21), not the source's immediately following textual summary, which has a Y/Z typographical swap. The source proves invariance of *all* its orbitals, hence all graphs with the given magic action, not just the illustrated X. For transparency an independent finite orbital check of the exact original block matrices is given in §4 below, which confirms the permutations without relying on the textual summary.

## 2. Actual faithful H₂⁺ corepresentation

Let B=C(H₂⁺) with the universal sudoku magic matrix (source §5, lines 672–676, and §8 Prop8.2)
\[
U=\begin{pmatrix}
p_{11}&q_{11}&p_{12}&q_{12}\\
q_{11}&p_{11}&q_{12}&p_{12}\\
p_{21}&q_{21}&p_{22}&q_{22}\\
q_{21}&p_{21}&q_{22}&p_{22}
\end{pmatrix}.
\tag{1}
\]
Its eight entries generate B; they are projections. Its coproduct is ΔU_{ij}=Σ_k U_{ik}⊗U_{kj}. Row and column sums give
\[
c:=p_{11}+q_{11}=p_{22}+q_{22},\qquad
1-c=p_{12}+q_{12}=p_{21}+q_{21}.
\]
Each summand is orthogonal in its row, so c is a projection. Every generating p or q is subordinate either to c or to 1−c, on both sides (a subprojection commutes with its containing projection). Hence c is central in B. The block-sum corepresentation
\[
X'=\begin{pmatrix}c&1-c\\1-c&c\end{pmatrix}
\tag{2}
\]
is actual magic and satisfies the coproduct rule. Explicitly Δc=Σ_{j=1,2}ΔU_{1j}=c⊗c+(1−c)⊗(1−c), since for k in the first half the sum Σ_{j=1,2}U_{kj} equals c and for k in the second half it equals 1−c. The other coproduct identities follow by complement.

Let S_W be the **scalar** permutation matrix of (13)(24) on four letters and define
\[
W'=cI_4+(1-c)S_W=
\begin{pmatrix}c&0&1-c&0\\0&c&0&1-c\\1-c&0&c&0\\0&1-c&0&c\end{pmatrix}.
\tag{3}
\]
It is two copies of X' after reordering (1,3,2,4), so is an actual magic corepresentation; it is deliberately not transitive. Let Y'=I₂ and Z'=X', T'=1. Form the block diagonal matrix V on the *same actual vertices of X* by replacing each original U,W,X,Y,Z,T block by U,W',X',Y',Z',1 respectively. This is a magic unitary and satisfies the genuine coproduct rule, since every block does and cross-block coefficients vanish.

## 3. Proof of adjacency commutation, for every graph at once

Let A be the scalar adjacency matrix of X. Write the two central sectors V_0=cV and V_1=(1−c)V. In the first sector, (1) consists of independent 2×2 magic blocks on the two pairs, with entries p₁₁,c−p₁₁ and p₂₂,c−p₂₂. Every non-U block is the identity in that sector. Thus each entry of V_0 is a scalar linear combination of c,p₁₁,p₂₂. Setting p₁₁,p₂₂ independently equal to c or 0 gives exactly the four scalar permutation matrices of σ_(0,b₂,b₃), multiplied by c. This statement is an identity of affine-linear expressions, not an assertion that the two projection variables commute.

In the other sector put e=1−c. The off-diagonal pair blocks of (1) have independent choices p₁₂,e−p₁₂ and p₂₁,e−p₂₁, all same-pair entries zero; W' is S_W, X',Z' are the flip and Y',T' fixed in this sector. Thus each entry of V_1 is a scalar linear combination of e,p₁₂,p₂₁. Independently assigning p₁₂,p₂₁ either e or 0 gives exactly the four scalar permutation matrices of σ_(1,b₂,b₃), multiplied by e, in some order.

Since A is scalar, each entry of AV_0−V_0A is αc+βp₁₁+γp₂₂, with α,β,γ complex numbers. The three evaluations of the formal expression at (c,p₁₁,p₂₂)=(1,0,0),(1,1,0),(1,0,1) give zero because the corresponding σ are ordinary graph automorphisms. Hence α=β=γ=0. No independence of actual operators and no commutation of p₁₁,p₂₂ is assumed; ordinary scalar affine linear algebra suffices. The same argument in the other sector yields AV_1=V_1A, and addition gives
\[
AV=VA.
\tag{4}
\]
Alternatively, the relevant permutation assignments are actual characters of B by the sudoku universal presentation, but the affine identities already prove the desired equality.

Therefore the universal graph quantum automorphism algebra surjects onto B by mapping its magic generators to V. This *-map preserves coproduct because V is a corepresentation. Surjectivity holds since at least one full U block occurs and its coefficients generate B. In compact quantum group language it is the required faithful inclusion H₂⁺⊂Qut(X). The precise same argument applies to the source's ten-vertex drawing, whose exhibited magic representation is diag(u^G0,w,x). We answer that H₂⁺ indeed acts on this graph. We never need to infer its edges visually; the source's exhibited G₀ action and classification give the stronger all-graph theorem.

## 4. Independent direct orbital check of the prior ordinary automorphism formulas

The source explicitly supplies C(G₀)=C⁴⊕M₂(C) and these actual matrices, §7 equations (7),(12)–(15), HTML lines 888–918. For a projection in this algebra encode its scalar support as a four-bit mask for f₁,...,f₄, and matrix part by label 0, P, Pbar, Q, Qbar, E, F, I. Here P=p from its display (7), Q=P^T, Pbar=I₂−P, Qbar=I₂−Q, E=E₁₁ and F=E₂₂. Orthogonality of nonzero rank-one matrix factors occurs exactly for the three complementary pairs P/Pbar, Q/Qbar, E/F. Indeed their normalized generating vectors are the coordinate vectors, the phase pairs (1,±e^{iπ/4})/√2 and (1,±e^{−iπ/4})/√2; cross inner products between the two phase pairs have absolute value |1±i|/2=1/√2, and cross inner products with either coordinate vector have absolute value 1/√2. Thus the product of two projections is nonzero iff their scalar masks overlap OR both matrix parts are nonzero and are not a complementary pair. This is an exact analytic criterion without approximation.

Apply it to every ordered block pair U,W,X,Y,Z,T. On the finite set of labelled pairs (i,k) in their two blocks, identify (i,k) with (j,l) whenever u^a_{ij}u^b_{kl}≠0. Any adjacency block for a G₀ action is constant on these equivalence classes: multiply its magic commutation relation on the left and right by the appropriate entries, or use source Proposition 5.2. The number of components of the equivalence relation for each ordered pair of block types is
\[
\begin{array}{c|rrrrrr}
 & U&W&X&Y&Z&T\\\hline
U&3&2&2&1&1&1\\
W&2&4&2&2&2&1\\
X&2&2&2&1&1&1\\
Y&1&2&1&2&1&1\\
Z&1&2&1&1&2&1\\
T&1&1&1&1&1&1
\end{array}.
\]
The accompanying standalone exact checker enumerates all 2025 entry products across the 36 ordered type pairs and all 1800 orbital-preservation checks for the eight permutations σ_b (each local set has size at most four). Every check passes. This reproduces the source's Theorem 7.12 permutation proof directly from its exact matrices (and confirms the correct Y/Z convention). There is no numerical dependence and no need for this finite checker in the main argument if invoking the published theorem.

Native Lean verification is pending.

## 5. Stronger interpretation: prescribed compatible extension is impossible exactly when W, Y, or Z occurs

The surrounding discussion in §8 also considers a **specified compatible chain** of quantum subgroups with the original G₀ action fixed. We can settle this stronger interpretation too, with opposite answer for the drawn action. This is distinct from the abstract faithful action result above.

**Exact classification.** Let q:C(Qut(X))→C(G₀) be a fixed faithful graph action. There exists a faithful H₂⁺ action Q:C(Qut(X))→C(H₂⁺) and a surjective Hopf *-map π:C(H₂⁺)→C(G₀) with q=πQ if and only if the transitive block decomposition of q has only U, X, T blocks. In particular the drawn q with W block does not extend compatibly through *any* copy of G₀ in H₂⁺, although the graph has the abstract faithful H₂⁺ action of §§1–3. The "if" follows from the source's Proposition 8.2 with its *canonical* quotient identifying U with u^G0 and X' with x, and trivial with trivial. We prove the converse completely.

### 5.1. The pair-preserving Hopf quotient of H₂⁺

The central projection c from (1) obeys Δc=c⊗c+e⊗e with e=1−c, ε(c)=1. Quotienting B by the relation c=1 makes all off-pair entries zero. The two diagonal 2×2 blocks are independent, with universal projections p_{11},p_{22}. Set a=2p_{11}−1 and d=2p_{22}−1 in this quotient. The sudoku universal presentation imposes no remaining relation beyond a=a*,d=d*, a²=d²=1: conversely any two involutions give the required two magic blocks. Thus this is exactly C*(Γ), for Γ=Z₂*Z₂ with group generators a,d. The quotient respects coproduct: in the quotient Δp_{11}=p_{11}⊗p_{11}+(1−p_{11})⊗(1−p_{11}), so Δa=a⊗a, and similarly for d. Counit and antipode are the group-dual ones. The resulting compact subgroup is the actual group dual of Γ. All statements also hold on the dense Hopf *-algebras.

On the canonical G₀ quotient π₀ of U in source §7, c maps to c₀=f₁+f₂+f₃+f₄, the scalar-summand projection. Quotienting C(G₀) by c₀=1 leaves its scalar algebra C⁴ (the M₂ block vanishes); this is a Hopf quotient, as follows from Δc₀ or simply from the following images of the group-likes:
\[
\bar a=f_1+f_2-f_3-f_4,\quad
\bar d=f_1+f_3-f_2-f_4,\quad
\bar a\bar d=f_1+f_4-f_2-f_3.
\tag{5}
\]
Together with 1=c₀ these are the four independent group-like basis elements of C[Z₂×Z₂]=C⁴. The square of Hopf quotients commutes:
\[
\begin{matrix}
 C(H_2^+) &\xrightarrow{\pi_0}& C(G_0)\\
 \downarrow c=1 &&\downarrow c_0=1\\
 C^*(\mathbb Z_2*\mathbb Z_2)&\longrightarrow & C[\mathbb Z_2\times\mathbb Z_2].
\end{matrix}
\]
The lower map sends a↦\bar a and d↦\bar d and hence is ordinary group abelianization.

### 5.2. A finite ordinary-set action of the infinite dihedral group dual has no rotational coefficient

Let a group dual \(\widehat{\Gamma}\) act by a finite magic corepresentation on the ordinary finite set algebra E=C^N. Its polynomial coaction induces a Γ-grading \(E=\bigoplus_{g\in\Gamma}E_g\), where \(\alpha(x)=x\otimes g\) for x∈E_g and the degree spaces are finite dimensional with only finitely many nonzero. This follows directly from the coproduct g↦g⊗g and coefficient comparison in the group algebra, or from ordinary unitary corepresentations of a group dual decomposing into group-like characters. The grading respects multiplication and involution, and E₁ is precisely the fixed-point algebra.

The minimal projections of E₁ are in degree1 and split E into invariant ordinary finite-set algebras with fixed algebra scalars. In such an ergodic block, any nonzero x∈E_g has x*x in scalar degree1. Positivity and x≠0 make x*x a positive scalar times the block identity, so x is invertible (the finite commutative block). Consequently the nonempty degree set H is closed under multiplication and inverse, and it is finite. Also each homogeneous space has dimension1, because for x,y of the same degree and x nonzero, x^{-1}y has degree1. Finally H is abelian, because nonzero homogeneous x,y are invertible and commute, so their product lies in both degrees gh and hg, forcing equality. Hence all coaction coefficients of a finite ordinary action of any group dual are supported on the union of its finite abelian subgroups. No faithful action assumption is needed here.

For Γ=Z₂*Z₂, reduced-word normal form gives every element as a rotation (ad)^k or reflection (ad)^k a. A nonzero rotation power has infinite order; each reflection has order2, and the product of distinct reflections is a nonidentity rotation. Thus any finite subgroup is {1} or {1,r} for one reflection r. Under abelianization to V4, the rotation (ad)^k maps to either 1 or \bar a\bar d, but every reflection maps only to \bar a or \bar d. Therefore after abelianization the coefficients of **any** finite H₂⁺ action restricted via c=1 belong to the three-dimensional linear space
\[
L=\operatorname{span}_{\mathbb C}\{1,\bar a,\bar d\}\subsetneq C^4,
\tag{6}
\]
which does not contain \bar a\bar d. It is important here that we are bounding individual coaction coefficients, not their generated algebra (which can of course generate the missing product).

### 5.3. The obstruction in W, Y, Z, and any embedding of G₀

In the exact source matrices w,y,z from Sect.7 (formulas (12),(14),(15)), a diagonal coefficient has scalar-summand part f₁+f₄ (with possible matrix part E₁₁/E₂₂). After imposing c₀=1, that coefficient equals
\[
 f_1+f_4=(1+\bar a\bar d)/2.
\tag{7}
\]
It is not in L by linear independence of the four Fourier basis elements in (5). Thus if the original graph action has any W, Y, or Z block, it cannot be the restriction of any H₂⁺ action under the canonical π₀, even if the H₂⁺ action is allowed to join old orbits or use entirely different block structures. Restricting a larger action to the pair-preserving group dual still obeys (6) globally, entry by entry. Relabelling the original vertices cannot remove such a coefficient.

The same holds for **every** possible surjective Hopf *-map π:C(H₂⁺)→C(G₀), not merely π₀. Indeed π(U) is a four-point magic corepresentation whose coefficients generate C(G₀). By the source's Proposition 7.1, a faithful G₀ magic representation must contain a U-type orbit, and all U-type actions are equivalent by permutation relabelling. Because its total dimension is four, π(U) is exactly u^G0 up to one simultaneous permutation of rows and columns. In addition U's sudoku form preserves the perfect matching with pairs {1,2},{3,4}; its image does too. For u^G0, the off-diagonal ordered orbitals are precisely the within-pair matching (four ordered edges) and between-pair K₂,₂ (eight ordered edges), by source Proposition7.2/7.3 or the exact U×U block of §4. A perfect matching contains exactly four ordered off-diagonal edges, so the only invariant perfect matching is the source within-pair one. Thus the relabelling can only preserve this unordered partition, with possible swap of the two pairs and possible internal swaps. Under simultaneous row/column permutations preserving each pair, the diagonal coefficient and off-diagonal coefficient of its internal 2×2 block are unchanged; swapping the pairs merely interchanges their identities. It follows that π(c)=c₀, and its induced scalar group-dual quotient sends a,d to \bar a,\bar d in either order. Consequently the forbidden space (6) is identical for every π. The same obstruction (7) excludes all compatible lifts when a W, Y, or Z block is present.

Conversely, if only U, X, T occur, use the actual lift V with these U, X', 1 blocks (no W,Y,Z), as in Proposition8.2 and our §§2–3. Under π₀, the exact original q coefficients are recovered U↦u^G0, X'↦x, 1↦1. Faithfulness and graph commutation already proved. This gives the complete iff.

The literal drawn §8 action diag(u^G0,w,x) therefore has the exact dichotomy:
* Does H₂⁺ itself act faithfully on that graph? **Yes**, by explicit V=diag(U,W',X').
* Does such an action extend the particular displayed G₀ action along any quantum subgroup embedding G₀⊂H₂⁺? **No**, by (7).
Thus both possible readings of the source's intermediate-embedding question are fully resolved. No graph-edge transcription or numerical search is required: the source's exhibited actual action is the exact input. For the broader class of all finite graphs, abstract existence always holds; compatible lifting is classified precisely by the block types. This stronger converse is not asserted in the original source. Credit its transitive classification and original partial affirmative Prop8.2, and Bichon 2008 for the standard group-dual action grading classification (proved directly above).

The full result, including both readings of the original question and all 2025 product and 1800 orbital checks, passed two independent internal adversarial reviews. The exact checker is [certificate.js](certificate.js).