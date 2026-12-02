# Three unrestricted Pauli settings do not imply a three-setting two-axis verification protocol

Jaime Nistal, with Codex (OpenAI).

## Result and original source

Ninnat Dangniam, Yun-Guang Han and Huangjun Zhu, [*Optimal verification of stabilizer states*, arXiv:2007.09713v1 (2020)](https://arxiv.org/abs/2007.09713), subsequently Phys. Rev. Research **2**, 043323, formulated Conjecture 1 in Section VII and the summary in Section VIII. It predicts that the local cover number of a graph state, its local cover number when each party has at most two Pauli axes available, and the minimum chromatic number in its local-Clifford orbit are equal. Equations (117)–(120) express the local cover number using spans of binary kernels. Proposition 6 gives the inequality from the two-axis cover number to the minimum local-Clifford chromatic number.

**The conjecture is false.** For every integer d≥24,000,000, there exists an actual simple graph on 3d vertices whose local cover number is exactly 3, while its two-local-axis cover number is at least 4. Thus its local-Clifford minimum chromatic number is also at least 4. The constant is a deliberately conservative counting threshold; the theorem is not a claim about the smallest counterexample.

This is an infinite-family existence proof, not a finite enumeration or an optimization of numerical instances. All substantive algebraic and counting steps, including existence, conversion to an actual simple graph, and the allowance for incomplete measurements, are verified in Lean. We located no prior resolution of this conjecture in exact-source searches; priority and independent human peer review are not claimed.

## 1. Binary linear algebra model

Let V=F₂^n with n=3d and standard dot product. Write V as the orthogonal direct sum

    V = C₁ ⊥ C₂ ⊥ C₃,

where each C_i is d-dimensional and isometric to the standard d-dimensional binary dot product. Such decompositions are obtained by applying an orthogonal linear isometry O to the three coordinate blocks.

Consider the subspace of V×V

    L = {(x₁+x₃, x₂+x₃) : x_i∈C_i}.

The parameterization is injective because the C_i form a direct sum. Hence dim L=n. The form ⟨x,z'⟩+⟨z,x'⟩ vanishes identically on L: products between distinct C_i vanish, and the C₃ contribution occurs twice in characteristic two. Thus L is a binary Lagrangian, or stabilizer subspace.

A complete local Pauli measurement setting is a choice of X, Z or Y at each site. Its compatibility constraint on a binary stabilizer (x,z) is respectively z_v=0, x_v=0 or x_v+z_v=0. Let W_M denote the subspace of L satisfying the constraints for setting M. The source's binary-kernel characterization says a collection verifies the target iff the sum of its compatible subspaces is all L.

The three homogeneous settings all-X, all-Z and all-Y yield exactly the parameter subspaces C₁,C₂,C₃. They therefore form a three-setting cover.

It remains to find a decomposition for which every three-setting cover necessarily uses all three Pauli axes at some one site.

## 2. Dimension criterion

Put ε=1/1000. We will construct a decomposition such that

1. every W_M has dimension at most (1+2ε)d;
2. every setting at Hamming distance at least 10εd from **each** homogeneous setting has dimension at most (1−8ε)d.

These conditions suffice. A two-setting cover cannot span dimension 3d. In a three-setting cover, if one setting is far from all homogeneous ones then the sum of the dimensions is at most (3−4ε)d<3d. Consequently all three settings are near homogeneous ones.

If two are near the same homogeneous setting of type i, their compatible spaces contain the common subspace of C_i vanishing at every site where either differs from type i. The union of their changed sites has size less than 20εd, giving common dimension at least (1−20ε)d. The dimension of the sum of all three is then at most

    3(1+2ε)d − (1−20ε)d = (2+26ε)d < 3d.

Thus the three near-homogeneous types must be distinct. The union of all three changed-site sets has size less than 30εd<3d, leaving a site where all three original distinct Pauli axes occur. This is forbidden in a two-local-axis cover. The desired separation follows.

## 3. Exact compression formula

For T a subset of the sites, let t=|T| and r_i(T)=rank of the coordinate projection C_i→F₂^T.

For a setting whose largest type class is S₁, put T=S₂∪S₃, so t≤2d. The argument is invariant under relabeling the three types. Set r=r₁(T), E=C₁⊥=C₂⊥C₃, and U=E∩F₂^T (vectors are extended by zero). By nondegeneracy of the coordinate dot product, dim U=a=t−r. Let P₂:E→C₂ be the orthogonal projection.

The S₁ constraints mean u=x₂+x₃ is supported on T, or u∈U. Then x₂=P₂u and x₃=u+x₂. The S₂ and S₃ constraints give x₁|S₂=x₃|S₂ and x₁|S₃=x₂|S₃. Equivalently,

    x₁|T = (u|S₂, 0|S₃) + P₂u|T.

The coordinate projection of C₁ is exactly the annihilator of U inside F₂^T. Thus an x₁ exists precisely when u belongs to the radical of the bilinear form

    B(u,v) = ⟨P₂u,v⟩ + ⟨u|S₂,v|S₂⟩   on U.

The map W_M→U given by u=x₂+x₃ has image ker B (regarding the form as a map to the dual) and kernel of dimension d−r. Rank-nullity gives the exact identity

    dim W_M + 2r + rank B = d+t.             (1)

In particular dim W_M≤d+t−2r.

We require two properties of O:
- **Good projection:** r_i(T)≥min(d,t)−εd for every i,T.
- **Good balanced compression:** for every measurement pattern and choice of distinct types i,j with t=number of sites not type i, if 1.99d≤t≤2d and r_i(T)≥0.999d, then the compressed form B associated to types i,j has rank greater than 0.01d.

These imply the dimension criterion. Indeed choose a largest type class i for each setting. Good projection and (1) bound all dimensions by d+2εd. If t lies between 10εd and (2−10ε)d, the sharper bound is d−8εd, using r≥min(d,t)−εd. If t≥(2−10ε)d, good projection gives r≥0.999d and good balanced compression gives rank B>0.01d; substitute these in (1) to get dim W_M<d−8εd. This proves both required conditions.

## 4. Counting preliminaries

All counts below concern finite sets of binary vector spaces and linear maps. Define

    E(N,k) = Σ_{j=0}^{k−1}(N−j)    (k≤N).

Then 2E(N,k)+k(k−1)=2Nk, so E(N,N)=N(N+1)/2.

**Independent Gram frames.** In a nondegenerate bilinear space of dimension N, the number of ordered independent k-tuples with any prescribed pairwise Gram entries is at most 2^E(N,k). After j independent vectors have been chosen, the next vector has prescribed inner products against them and is therefore in at most one coset of their orthogonal complement, of size 2^(N−j). Multiplication proves the bound. If an initial independent a-tuple is fixed, the count is at most 2^[E(N,k)−E(N,a)].

**Subspaces.** The number of k-dimensional subspaces of an N-dimensional binary space is at most 2^[k(N−k)+k]. At most 2^(Nk) ordered independent k-tuples exist, and each k-space has at least 2^[k(k−1)] ordered bases: the number of choices for the next basis vector is 2^k−2^j≥2^(k−1) at each step. Similarly the number of k-spaces above a fixed s-space is at most 2^[(k−s)(N−k)+(k−s)], using the quotient. The number meeting a fixed u-dimensional subspace in at least s dimensions is therefore at most

    2^[s(u−s)+s+(k−s)(N−k)+(k−s)],

by selecting an s-space in the intersection and summing over all choices.

**Orthogonal group size.** For the orthogonal isometries of the standard N-dimensional binary dot product, |O(N,2)|≥2^floor((N−2)^2/2) when N≥2. To see the lower bound, let c be the all-ones characteristic vector, so x·x=x·c. When N is odd, c has norm one and its orthogonal complement is alternating and nondegenerate of dimension N−1. When N is even, span(c,e₁) is nondegenerate, and its orthogonal complement is alternating and nondegenerate of dimension N−2. The symplectic isometries of that complement extend to orthogonal isometries of the entire space.

A nondegenerate alternating space of dimension 2m has at least 2^(2m²) symplectic isometries by recursively choosing a symplectic basis. There are 2^(2m)−1≥2^(2m−1) possible nonzero first vectors, and 2^(2m−1) vectors pairing to one with the first; recurse on the orthogonal complement of this hyperbolic pair. The product lower bound is 2^Σ(4j−2)=2^(2m²). This proves the orthogonal group estimate without appealing to a classification of characteristic-two groups.

## 5. Counting projection failures

We count O in O(3d,2) failing each condition and show their union is smaller than the full group. Denote

    Gexp = floor((3d−2)^2/2),
    Fexp = E(d,d)+E(2d,2d),
    w = floor(d/1000).

For fixed i,T, failure of good projection means that the image block C_i meets the coordinate complement F₂^{Tᶜ} in at least

    s = d−min(d,t)+w

dimensions. (The strict failure actually permits a stronger threshold; this weaker one suffices.) If s cannot fit the intersection there are no failures. Otherwise the subspace count of Section 4, with N=3d, u=3d−t, k=d, gives at most 2^[2d²+d−w²] possibilities for C_i, since s≥w and t−d+s≥w.

For each fixed image block C, the number of O carrying the coordinate block to C is at most 2^Fexp. Indeed relative to any fixed such isometry the freedom is an isometry of the original d-block and its orthogonal 2d-complement; count each by independent Gram frames. Thus for fixed i,T the bad count is at most

    2^projectionExp,   projectionExp=2d²+d−w²+Fexp.

There are 3·2^(3d) pairs i,T. For d≥24,000,000, w²≥20d, and the explicit exponent inequality

    projectionExp+3d+2 ≤ Gexp−2

follows from Fexp=(5d²+3d)/2 (with natural-number arithmetic; the Lean proof keeps all exponents exact). Since 3≤2², the entire union of projection failures has size at most 2^(Gexp−2).

## 6. Counting balanced-compression failures

Fix a setting and distinct chosen types i,j. If the size or rank thresholds are not satisfied, no balanced-compression failure occurs. Otherwise fix the image block C_i=C. Define U=C⊥∩F₂^T, dimension a=t−r. For the balanced thresholds,

    0.99d≤a≤1.001d.

Choose an ordered basis u₁,...,u_a of U. Any O with this fixed image block determines inverse images O⁻¹u_l, each supported in the other two coordinate blocks. Write their coordinates as columns of two d×a matrices Q,H. Isometry yields

    QᵀQ + HᵀH = Gram(u₁,...,u_a).

The compressed form B in (1) satisfies

    B = QᵀQ + Gram(u₁|S_j,...,u_a|S_j)

in this fixed basis. Hence specifying B fixes both Gram matrices of Q,H.

**Low-rank forms.** There are at most 2^(2ak) bilinear forms on U of rank at most k, since each associated linear map U→U* factors through F₂^k. This uses at most 2^(ak) maps on each side of the factorization. Here k=floor(d/100).

**Arbitrary fixed-Gram matrices.** For any prescribed a×a Gram matrix, the number of d×a binary column matrices with that Gram matrix is at most

    2^[a + floor((d+a+1)²/6)].

To prove this, select an independent subset of b columns spanning every column. At most 2^a subsets of column indices exist. For a fixed such subset the independent columns have at most 2^E(d,b) possibilities by Section 4; each remaining column lies in their b-space, contributing at most 2^[b(a−b)] in total. Since

    6(E(d,b)+b(a−b)) ≤ (d+a+1)²,

the displayed bound follows by summing over the subsets. The inequality follows by completing the square, using the exact formula for E(d,b).

For fixed C, the possible compressed forms and inverse image tuples in a bad balanced event are therefore bounded by

    2^Z,
    Z = 2a floor(d/100)+2a+2 floor((d+a+1)²/6).

For any prescribed tuple, the freedom of O is an isometry on the d-block and an isometry on the 2d-complement with an initial independent a-tuple fixed. Section 4 bounds this by

    2^H,   H = E(d,d)+E(2d,2d)−E(2d,a).

Combining, for each fixed C the bad count is at most 2^[Z+H]. When d≥100 and 0.99d≤a≤1.001d, the simple conservative scalar bounds are

    100 Z ≤ 139 d² + 300d,
    100 H ≤ 102 d² + 200d.

For example use 100a≤101d, 100(d+a+1)≤202d, 100(2d−a)≤101d, and the exact tail identity 2(E(2d,2d)−E(2d,a))=(2d−a)(2d−a+1). Thus Z+H≤floor(241d²/100)+5d. There are at most 2^(2d²+d) possible image blocks C by the subspace bound, so the total count for a fixed setting and pair of types is at most

    2^balancedExp,   balancedExp=floor(441d²/100)+6d.

There are at most 9·3^(3d) different choices of a setting and two types. Since 9≤2⁴ and 3^(3d)≤2^(6d), their union has size at most 2^[balancedExp+6d+4]. For d≥24,000,000, exact arithmetic gives balancedExp+6d+4≤Gexp−2.

The two bad unions together thus have size at most 2·2^(Gexp−2)<2^Gexp≤|O(3d,2)|. At least one O is good. Sections 2–3 prove the three-setting obstruction for its actual Lagrangian subspace.

## 7. Realization by an actual simple graph

For completeness, we explain the binary graph realization used in the checked development. Write x,z for the two coordinate maps from the n-dimensional parameter space onto V. Choose a largest partial independent collection of coordinate functionals, at most one of x_v,z_v per site. If a site is not selected, both its functionals lie in the span of the selected ones, by maximality.

Let w annihilate every selected functional. Its two components vanish at every unselected site. Swap x_v,z_v where needed so that selected functionals are the new first components. At selected sites the first component of w vanishes. Isotropy with every parameter vector implies that the linear combination of the selected first-component functionals whose coefficients are the second components of w is zero. Their independence forces all those second components to vanish. The joint coordinate parameterization is injective, so w=0. Thus the chosen first components are a full independent family, one per site.

After the swaps the first-coordinate map is invertible, and L is the graph of a linear matrix A. Isotropy gives A=Aᵀ. At each site, if its diagonal coefficient is one, apply the shear z_v↦z_v+x_v; this removes the diagonal and preserves isotropy. The resulting symmetric zero-diagonal binary matrix is the adjacency matrix of an actual simple graph G.

The swaps and shears each permute the three local Pauli axis labels, independently at each site. The graph-form parameter change maps the compatible subspace for every original setting to that of the relabeled setting. Hence it preserves spanning covers, as well as the assertion that a triple uses at most two axes at each site. The counterexample obtained above is therefore a genuine graph-state counterexample, not a different family of subspaces.

Finally, an incomplete setting with no measurement at some site requires both binary components there to vanish. It can be extended to any chosen Pauli axis at that site without shrinking its compatible subspace. If a triple uses at most two active types per site, fill all absent measurements using one of those two types (or any type if neither is used). Consequently a three-setting restricted partial cover would give a complete restricted cover, impossible. Two settings, complete or incomplete, can be duplicated to give such a triple; so none suffice. The unrestricted local cover number is exactly 3.

## 8. Mechanical verification

- `QuantumCover.numeric_counterexample_family` and `QuantumCover.source_conjecture1_false`: literal source numerical invariants, defined as minima over all finite measurement families, and exact negation of their conjectured equality.
- `QuantumCover.counterexample_family`: all d≥24,000,000, actual simple graph with complete three-setting cover and no two-axis-restricted complete triple.
- `QuantumCover.partial_counterexample_family`: stronger exact source formulation with incomplete settings, including impossibility of every two-setting cover.
- `QuantumCover.not_conjecture1` and `QuantumCover.not_conjecture1_partial`: explicit negation of the universal implication required by Conjecture 1.

The development uses actual finite Mathlib vector spaces over ZMod 2, explicit linear maps, true submodule spans and dimensions, actual finite cardinalities, actual simple graphs and adjacency action. The quantum measurement characterization is exactly the binary-kernel formulation in the source (equations (75), (117)–(120), Lemma 15); the proof of its mathematical refutation assumes no unproved geometric, analytic, counting, probabilistic or graph realization lemma. Every counting estimate is proved over finite sets, with natural exponents, and existence follows by strict finite cardinal inequality.

All selected Lean theorems depend only on propext, Classical.choice and Quot.sound. There are no placeholders or added axioms. The complete package includes a standalone exact Challenge and comparator, and local strict replay is recorded separately. This refutes Conjecture 1 only; neither conjecture about optimal spectral verification gap (Conjectures 2 and 3) is asserted solved.
