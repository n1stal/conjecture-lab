# An unbounded separation of local Pauli cover numbers

We strengthen the resolution of Dangniam–Han–Zhu Conjecture 1, arXiv:2007.09713v1, Eq. (117)–(120), by showing that for every integer k≥3 there is an actual finite graph G with local cover number 3 and restricted two-Pauli-axis local cover number >k. Our construction uses O(k^4) sites. Both numbers are exactly the numerical invariants in the cited paper: dimension of the span of the binary stabilizer test spaces, using arbitrary local Pauli measurement settings, with or without the restriction of at most two distinct nonidentity axes at each site. The equivalence between partial and complete settings and graph-state realization is proved in the original package, not assumed.

## 1. Orthogonal construction and compression

Write N=3d, V=F₂^N=E₀⊥E₁⊥E₂, with each coordinate block Eᵢ of dimension d, and choose an orthogonal map O of V. Write Cᵢ=OEᵢ. For x=(x₀,x₁,x₂), the stabilizer vectors are (O(x₀+x₂), O(x₁+x₂)). This is an injective isotropic parametrization. Its three homogeneous settings have complementary test spaces E₀,E₁,E₂ and therefore cover V.

For a setting m, choose a dominant axis i such that T={v:m(v)≠i} has cardinality t≤2d. Let r be the rank of coordinate restriction Cᵢ→F₂^T and U=Cᵢ⊥∩F₂^T, a=dim U=t−r. Let S={v:m(v)=j} for one of the other axes j, and Pⱼ be the orthogonal projection onto Cⱼ. The compression B:U×U→F₂ is B(u,v)=dot(Pⱼu,v)+dot(mask_S u,v). The remainder map of the test space, sending x to O(x−xᵢ), has image precisely ker B, and its kernel has dimension d−r. These identities are exact finite linear algebra proved in the foundational package.

Call O slack-good with parameter e if, for every block and coordinate set T, r≥min(d,|T|)−e. Call it radical-good with parameter l if for every setting m and every i with |T|≤2d and j≠i, the above compression has radical dimension <l. We show such O exist when the explicit parameters below are used.

## 2. Obstruction to arbitrarily many restricted settings

For a slack/radical-good O, each setting with dominant i and t≥d has test dimension <l+e. For every setting with dominant i, the projection of its test space onto any other block has dimension <l; it factors through the remainder.

Given k settings that collectively use at most two Pauli axes at each site, choose their dominant axes individually. There is at least one axis p that never occurs as the dominant axis of a setting with t<d. Otherwise pick one such setting per axis. The union of the three changed-site sets has cardinality <3d; outside their union all three axes occur, contradiction. Consequently each of the k test spaces has image in E_p of dimension <l+e: either p is not its dominant axis, or it is dominant with t≥d. The sum of these projections has dimension <k(l+e), which cannot span E_p if k(l+e)<d. Thus no restricted family of k settings covers V.

The local graph-state realization (local axis swaps and shears) preserves the two-axis restriction for every family. Complete settings suffice, since one may fill inactive sites with one of the already used local axes. Thus the graph has restricted cover number >k (smaller families can be padded). Its unrestricted cover number is exactly 3, because the three homogeneous settings cover, and a family of at most two settings automatically obeys the two-axis restriction.

## 3. Counting the exceptional maps

Use E(n,b)=sum_{j=0}^{b-1}(n−j). An independent b-frame in a nondegenerate n-dimensional orthogonal space with a prescribed Gram matrix has at most 2^{E(n,b)} possibilities; at each extension there are at most 2^{n-j} solutions to the j preceding independent linear equations. If a Gram-constrained frame of length l need not be independent and 2l≤n, choosing its basis positions and coefficients gives at most 2^{l+E(n,l)} possibilities. This follows by choosing b of the l positions and using E(n,b)+b(l−b)≤E(n,l). The upper bound for the number of dimension b subspaces of an n-space is 2^{b(n−b)+b}.

Fix a block i, T. Failure of the slack condition forces dim(Cᵢ∩F₂^{T^c})≥d−min(d,t)+e. Counting such Cᵢ by a chosen subspace of dimension s=d−min(d,t)+e in that intersection gives exponent at most 2d²+d−e². There are at most 2^{I(d)} orthogonal maps taking Eᵢ to any fixed Cᵢ, where I(d)=E(d,d)+E(2d,2d). Thus the number of maps violating a particular slack event is ≤2^{2d²+d−e²+I(d)}.

Now fix i,j,m with t≤2d and a fixed image Cᵢ. In any bad radical event with the slack condition holding and radical dimension ≥l, choose a dimension l subspace D of ker B. There are at most 2^{l(a−l)+l} possibilities. Choose an independent basis u₁,…,u_l of D and extend it to an independent a-frame of U. Count inverse frames w_s=O^{-1}u_s in the 2d-dimensional nondegenerate complement Eᵢ^⊥. Let j,k be the other two blocks, and D'=O^{-1}D, U'=O^{-1}U.

Because t≤2d and hence |T^c|≥d, slack-goodness on T^c bounds dim(C_j∩F₂^T), dim(C_k∩F₂^T) by e. Their counterparts dim(U'∩E_j), dim(U'∩E_k) are therefore ≤e. The projections of D' onto either block have rank ≥l−e, since their kernel lies in the other block. Put S₀=P_jD'⊕P_kD' (here projections are on input blocks). Then dim S₀≥2l−2e and dim(U'∩S₀)≤l+e: for w=P_jx+P_ky∈U' with x,y∈D', the vector w+y=P_j(x+y) belongs to U'∩E_j, hence w∈D'+(U'∩E_j). For every prefix P_t=span(w₁,…,w_t) we conclude dim(P_t+S₀)≥t+l−3e.

The radical identity B(D,U)=0 prescribes the pairings of each of the first l inverse vectors' projected parts against every corresponding block component of all later inverse vectors. The pairings for block j follow by definition of B; those for block k follow by subtracting from the fixed total Gram matrix. Therefore the first l block-j and block-k coordinate frames each have a prescribed Gram matrix and can be fixed in at most 2^{2(l+E(d,l))} ways jointly. Once these are fixed, S₀ is fixed, and the first l full inverse vectors are fixed. Each later vector must have prescribed pairings against both P_t and S₀, yielding at most 2^{2d−t−l+3e} possibilities at extension t. Thus the full inverse-frame count, after the first prefixes, is ≤2^{E(2d−l+3e,a)−E(2d−l+3e,l)}. A fixed independent inverse a-frame and fixed Cᵢ leave at most 2^{F(d,a)} orthogonal-map extensions, with F(d,a)=E(d,d)+E(2d,2d)−E(2d,a).

Combining the image Cᵢ count (≤2^{2d²+d}), D choices, initial projected frame counts, remaining prefix extensions, and residual orthogonal-map count, gives exponent
  2d²+d+l(a−l)+l+2(l+E(d,l)) + E(2d−l+3e,a)−E(2d−l+3e,l)+F(d,a).
Compared to 2d²+d+I(d) the gain is exactly l(l−1)/2−3l−3e(a−l). If e≥1, 100e≤d, 3e≤l, 2l≤d, and l²≥100de, using a≤d+e shows that gain is at least 40de. Thus each bad radical event has count ≤2^{2d²+d+I(d)−40de}.

## 4. Union and explicit parameters

The orthogonal group on F₂^{3d} has size ≥2^{floor((3d−2)^2/2)} (proved in the foundational package by recursive symplectic hyperbolic-basis counting; both parities handled). The number of slack events is at most 3·2^{3d}. The number of radical events is at most 9·3^{3d}. If also e²≥20d then the total number of maps in each of the two failure unions is ≤ one quarter of the orthogonal group. Thus an orthogonal map avoiding both unions exists.

For integer k≥3 put t=2k+4, e=3000t², d=100t²e=300000t⁴, and l=100te. Then e²=30d, l²=100de, 3e≤l, 2l≤d, and k(l+e)<d. This gives an actual graph on 3d=900000(2k+4)^4 sites with unrestricted cover number 3 and restricted cover number exceeding k. In particular the ratio and the additive difference between the two cover numbers are both unbounded. The construction is entirely existential finite counting, so it does not identify which graph on that many sites works.

## References and novelty

Dangniam, Han, Zhu, *Optimal verification of stabilizer states*, Phys. Rev. Research 2 (2020), 043323, arXiv:2007.09713, Conjecture 1. The argument here strengthens the disproof of the first equality rather than merely giving another counterexample. Exact-name literature searches found the 2020 conjecture but no pre-existing unbounded separation. This is a research result subject to independent check, not a claim of peer-reviewed acceptance.
