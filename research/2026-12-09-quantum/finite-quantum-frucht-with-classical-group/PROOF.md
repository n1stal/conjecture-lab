# Finite genuinely quantum symmetry with every prescribed finite classical automorphism group

**Jaime Nistal · Conjecture Lab · AI-assisted research with OpenAI Codex**  
**Released 9 December 2026.** Mathematical proof independently audited twice; novelty is provisional, not externally peer reviewed. Native Lean verification is pending.

## Exact original question

Josse van Dobben de Bruyn, David E. Roberson and Simon Schmidt, *Asymmetric graphs with quantum symmetry*, Proc. London Math. Soc. 2025, DOI 10.1112/plms.70098, https://londmathsoc.onlinelibrary.wiley.com/doi/full/10.1112/plms.70098 (also arXiv:2311.04889), final paragraph of §8 (published HTML line829), explicitly leave open whether for EVERY finite classical group Γ there exists a finite graph H with Aut(H)≅Γ and genuinely larger but finite-dimensional quantum automorphism group Qut(H). Their Theorem8.6 proves existence of genuine quantum symmetry for all Γ, but their construction is disjoint union, which produces a free product and is infinite-dimensional for Γ≠1. The open question is precisely the finite-dimensional replacement, not the already solved existence of asymmetric graphs with quantum symmetry (TheoremA).

We prove a full affirmative answer. In fact for every finite Γ there is a CONNECTED ordinary uncolored simple graph with
\[
Qut(H)\cong\widehat{3.A_7}\times\Gamma,\qquad
Aut(H)\cong\Gamma,\qquad
\dim C(Qut(H))=7560\,|\Gamma|.
\]
Here 3.A_7 is the perfect triple cover of A_7 identified in the source's Remark6.9; the direct product is the compact quantum group tensor product, not a free product. A conceptual new graph tensor closure construction works for arbitrary two graph quantum automorphism groups, so a single fixed finite asymmetric quantum example suffices.

Prior-art screen: exact source question, title/authors, finite-dimensional genuine quantum symmetry with every finite group, "Frucht property direct products" and "tensor products quantum automorphism group", and exact registry searches (Conjectures.io, Palomar, TrureTuring, LTS, Hexagon) turned up the original published open question and standard ordinary Cartesian/tensor product formulas under hypotheses, but no general unrestricted tensor closure via the incidence graph below and no completion of this exact question. LAIF arXiv:2612.01141v1 has no Frucht match. The original weak/strong prior quantum Frucht results are not claimed anew: general finite quantum groups realized as quantum automorphism groups of finite QUANTUM graphs is known (Brannan–Gromada–Matsuda–Skalski–Wasilewski 2025), and arbitrary compact quantum groups cannot all be realized by ordinary graphs (Banica–McCarthy). Here ordinary graphs and preserving two already realizable groups are essential. Novelty provisional. Native Lean verification is pending.

## 1. Exact graph tensor-realization lemma

Let X,Y be arbitrary nonempty finite ordinary simple graphs, with possibly different numbers of vertices. Construct the following finite vertex-colored ordinary simple graph Z. It has three distinct vertex colors, with color classes
\[
V(X),\qquad V(Y),\qquad V(X)\times V(Y),
\]
interpreted as disjoint tagged copies. The first two classes induce exactly X and Y respectively. The third class is independent. Each pair vertex (x,y) has precisely two neighbors, the coordinate vertices x in the first class and y in the second class. There are no other edges. This is a literal unweighted undirected simple graph, not a tensor adjacency with potential weights.

Write U,V,W for the three magic blocks of the fundamental magic matrix of the color-preserving Qut(Z). These blocks are square matrices over its universal unital C*-algebra. With rows indexed by output vertices, define the scalar rectangular matrices F_X, F_Y by
\[
(F_X)_{a,(x,y)}=\delta_{a,x},\qquad
(F_Y)_{b,(x,y)}=\delta_{b,y}.
\]
These are the ACTUAL adjacency blocks between the coordinate classes and the pair class. The two ordinary graph adjacency conditions on the first two blocks are
\[
A_X U=U A_X,\qquad A_Y V=V A_Y.
\]
The two rectangular adjacency intertwiner equations are
\[
F_X W=U F_X,\qquad F_Y W=V F_Y.
\]
Their transposes as intertwiners (F_X^*U=WF_X^*, similarly Y) are equivalent by unitarity, since these scalar rectangular blocks are real and the full adjacency is symmetric. The third diagonal adjacency block is zero, as are the other off-blocks.

For any fixed input pair (x,y) and arbitrary output coordinates a,b these two displayed incidence equations imply
\[
U_{a,x}=\sum_{d\in V(Y)} W_{(a,d),(x,y)},\qquad
V_{b,y}=\sum_{c\in V(X)} W_{(c,b),(x,y)}.
\]
Crucially the two sums are in the SAME column of W, which is a partition of unity into orthogonal projections. Therefore the sums commute and their product in either order is the unique common summand,
\[
U_{a,x}V_{b,y}=V_{b,y}U_{a,x}=W_{(a,b),(x,y)}.\tag{1}
\]
This holds for every pair a,x and b,y, so ALL entries of U commute with ALL entries of V. The W entries are determined by these products, not extra degrees of freedom.

Let A=C(Qut(X)), B=C(Qut(Y)) be the actual universal graph quantum automorphism algebras. Their maps into C(Qut(Z)) induced by the U,V blocks have commuting ranges by (1), hence the universal maximal tensor product gives a surjective unital *-homomorphism
\[
A\otimes_{\max} B\longrightarrow C(Qut(Z)).
\]
Surjectivity follows because all W entries are generated by U,V.

Conversely in A⊗max B the canonical copies U_0=u_X⊗1 and V_0=1⊗u_Y commute entrywise. Define W_0 on V(X)×V(Y) by (W_0)_{(a,b),(x,y)}=(U_0)_{a,x}(V_0)_{b,y}. It is magic: products of commuting projections are projections, orthogonality for distinct output pairs in the same input column follows from orthogonality in at least one coordinate, and row/column sums are 1 by separately summing the two factors. The two incidence equations follow by summing over b or a, respectively; for example Σ_b W_(a,b),(x,y)=U_ax. The transposed equations likewise follow by unitarity, and the internal adjacency constraints are those of the original universal algebras. Thus the block diagonal matrix U_0⊕V_0⊕W_0 is the actual magic automorphism matrix of Z preserving its three colors. Its universal property gives the reverse *-homomorphism, inverse on each generator by (1). The two maps intertwine coproducts because U and V are actual independent corepresentation blocks; equivalently coproduct of (1) is the tensor-product corepresentation multiplication on W. Hence
\[
C(Qut(Z))\cong A\otimes_{\max} B.\tag{2}
\]
This is at the level of FULL universal C*-algebras and compact quantum groups, with no finite-dimensional representation assumption. It is not an assertion that an ordinary Cartesian product of X and Y necessarily has this symmetry group.

Classically, an automorphism of Z preserving colors must permute the coordinate classes by arbitrary elements σ∈Aut(X), τ∈Aut(Y); each pair vertex is forced to go to (σ(x),τ(y)) by its unique two coordinate neighbors. Conversely these permutations preserve every edge. Thus Aut(Z)=Aut(X)×Aut(Y) exactly.

## 2. Remove colors while preserving both groups

Use the original paper's own Def4.6, Thm4.7, Cor4.8(c,d), which apply to ARBITRARY vertex-colored graphs and preserve compact quantum groups including the coproduct as well as classical automorphism groups. This is not the earlier restricted edge-color decoloring procedure requiring extra orthogonality. Give the three colors labels (1,0),(2,0),(3,0). Explicitly add 5,6,7 path vertices for the three colors, each chain connected at its first vertex to every original vertex of the corresponding color and at its second vertex to one common new vertex. Forget all colors. Their proved theorem shows this uncolored graph dc(Z) retains Qut(Z) and Aut(Z) and is connected. It is an ordinary simple graph with
\[
|V(dc(Z))|=|V(X)|+|V(Y)|+|V(X)|\,|V(Y)|+19 .
\]
Thus the class of compact quantum groups realizable as ordinary finite graph quantum automorphism groups is closed under the universal tensor product of their function C*-algebras (indeed via connected graph realizations). In the finite-dimensional situation needed below, maximal and minimal tensor products coincide.

The source's exact theorem is at HTML lines474–502: Def4.6 gives this construction, Thm4.7 preserves QIso and Δ, and Cor4.8(c,d) literally says both Aut and Qut are unchanged. All endpoint graphs are genuinely uncolored, unlike just giving a colored relational result.

## 3. Apply to every finite group Γ

The original paper itself proves both ingredients without the tensor construction.

* Its Theorem6.8 and Remark6.9 (published lines729–733) construct a finite ordinary graph X=G'(M_{A_7},0) with trivial classical automorphism group and Qut(X) dual to the perfect triple cover 3.A_7, a finite group of order 7560. They provide exact GAP computation code for this identification; we cite their published theorem/receipt, not claim to have rerun GAP. They also give A_8 as another finite example. The full group C*-algebra of a finite group has complex dimension its order. Since 3.A_7 is nonabelian and perfect, C(Qut(X)) is noncommutative, and its character group is trivial. Thus this X is both asymmetric and genuinely quantum. This is their prior example, expressly not the new result.
* Its Definition8.1 and Theorem8.4, Remark8.5 (published lines789–822) give, for every finite group Γ including orders1,2, a finite nonempty ordinary graph Y=G_Γ with Aut(Y)≅Γ and Qut(Y)=Aut(Y) as classical compact group. Thus C(Qut(Y))=C(Γ), the commutative finite-dimensional function algebra of dimension |Γ|.

Apply §1–2 to these two graphs. Equation (2) gives exactly
\[
C(Qut(dc(Z)))\cong C^*(3.A_7)\otimes C(\Gamma).
\]
Its dimension is 7560|Γ|, finite, and it is genuinely noncommutative since the first factor embeds (e.g. tensor with unit, evaluate the second factor at its identity character). Its maximal classical subgroup is Γ, either by the direct classical computation and decoloring, or since every character on C^*(3.A_7) is trivial by perfection. The coproduct is the corresponding direct product compact quantum group coproduct. Thus Qut(dc(Z)) strictly differs from Aut(dc(Z)) yet is finite-dimensional for EVERY finite Γ, including the trivial group.

This is exactly the stronger finite-dimensional replacement asked at the end of §8, and in fact fixes the finite nonclassical factor uniformly for all Γ. It avoids the original disjoint-union free-product obstruction by the explicit pair-incidence commutation forced by one magic column. No separate claim about solving the general quantum Frucht realization problem for all quantum permutation groups.

## All alternating homogeneous solution groups — van Dobben de Bruyn–Roberson–Schmidt Remark 6.9

## Exact question and prior result

J. van Dobben de Bruyn, D. E. Roberson and S. Schmidt, *Asymmetric graphs with quantum symmetry*, Proc. London Math. Soc. (2025), DOI 10.1112/plms.70098, https://londmathsoc.onlinelibrary.wiley.com/doi/full/10.1112/plms.70098 (preprint arXiv:2311.04889, 2023). Definition 6.1 and Proposition 6.2 (HTML lines 641–660) define, for a finite group \(H\), a binary homogeneous solution group \(F(H)=\Gamma(M_H,0)\) generated by actual order-two elements \(h\in H\) with names \(x_h\), with precisely the relations
\[
x_h^2=1,\qquad x_hx_k=x_kx_h\ \text{when } hk=kh,\qquad
x_hx_k=x_{hk}\ \text{when }h\ne k,\ hk=kh.
\]
Indeed two distinct commuting involutions and their product are the three elements in a row of \(M_H\). There is no central sign generator in the homogeneous group.

Their Remark 6.9 (published lines 730–732) reports an exact GAP computation \(F(A_7)\cong 3.A_7\) and \(F(A_8)\cong A_8\), states that finiteness is unknown for \(n\ge9\), and explicitly conjectures
\[
F(A_n)\cong A_n\quad\text{for every }n\ge8.
\]
We prove this exact whole conjecture uniformly, using their own published finite base case and the classical Carmichael presentation. In particular ALL their alternating groups in this graph family have finite-dimensional quantum automorphism group, with exact dimensions \(7560\) at \(n=7\) (prior result) and \(n!/2\) for every \(n\ge8\) (new extension). The fixed finite base case is credited; we did not rerun GAP.

The later paper by J. van Dobben de Bruyn and W. Slofstra, *An Adian–Rabin theorem for quantum automorphism groups of graphs*, arXiv:2610.40590v1 (October 2026), Lemma 2.4 explicitly confirms the **canonical** isomorphism \(F(A_8)\to A_8,\ x_h\mapsto h\), citing 2025 Remark 6.9. It uses this for an unrelated construction, not a general alternating result. Even the original abstract isomorphism suffices: the canonical evaluation is surjective because \(A_8\) is generated by involutions, and finite groups of the same order make that surjection an isomorphism.

Expanded searches of the authors/title, exact Remark 6.9, \(M_{A_n}\), alternating solution groups, "Carmichael" plus solution group, and indexed Conjectures.io, Palomar, LTS, TrureTuring, EvidencePress, Hexagon, EulerSolve and IsItSolved did not reveal an exact all-\(n\) prior proof. As always priority is provisional. This is a short elementary extension of the credited finite computational result rather than a new computation of the seed.

## Theorem and proof

Fix \(n\ge8\) and write \([n]=\{1,\ldots,n\}\). For any subset \(S\subseteq[n]\), denote by \(A(S)\) the alternating permutations supported on \(S\), fixing the complement. Let \(G=F(A_n)\). All permutation products below act rightmost first.

**1. Exact local copies of \(A_8\).** For every 8-element set \(S\), relabeling the known finite base gives a canonical isomorphism \(e_S:F(A(S))\to A(S)\), \(x_h\mapsto h\). Because every defining relation of \(F(A(S))\) holds in \(G\) for the corresponding supported involutions, its generator map gives a homomorphism \(j_S:F(A(S))\to G\). Set
\[
\iota_S=j_S e_S^{-1}:A(S)\longrightarrow G.
\]
In particular \(\iota_S(h)=x_h\) for every nonidentity involution of \(A(S)\). Evaluation \(\pi:G\to A_n,\ x_h\mapsto h\) is well-defined by the actual relations. The composite \(\pi\iota_S\) is the ordinary insertion \(A(S)\hookrightarrow A_n\); hence these are indeed local embedded copies. We do not assume compatibility for arbitrary intersections; we prove exactly the compatibility needed next.

**2. Canonical lift of every 3-cycle.** For distinct letters \(a,b,c\), choose two further distinct letters \(r,s\) outside them and define
\[
L(a,b,c)=x_{(ab)(rs)}\,x_{(bc)(rs)}.
\]
The two involutions need not commute, and no such commutation is assumed. In ordinary permutations their product is \((ab)(bc)=(a\,b\,c)\). Given two choices of auxiliary pairs, their union with \(a,b,c\) contains at most seven letters. Put all of them into an 8-element set \(S\). Both candidate products in \(G\) are the image under the single homomorphism \(\iota_S\) of the same actual 3-cycle; consequently they are equal. Thus \(L(a,b,c)\) is independent of the auxiliary pair, and for **every** 8-element set \(S\) containing \(a,b,c\), we may choose the pair inside \(S\) to obtain
\[
L(a,b,c)=\iota_S((a\,b\,c)).
\tag{1}
\]

**3. A homomorphism from the full alternating group.** For \(i=3,\ldots,n\), put \(y_i=L(1,2,i)\). For each \(i\), an 8-set containing \(1,2,i\) and (1) give \(y_i^3=1\). For each distinct \(i,j\), choose a common 8-set containing \(1,2,i,j\); (1) gives
\[
(y_iy_j)^2=\iota_S\big(((1\,2\,i)(1\,2\,j))^2\big)=1.
\]
Indeed the ordinary product is the double transposition \((1\,i)(2\,j)\). These are exactly the relations of the classical Carmichael presentation
\[
A_n=\left\langle a_i=(1\,2\,i)\ (3\le i\le n)\ \middle|\ 
a_i^3=1,\ (a_ia_j)^2=1\ (i\ne j)\right\rangle.
\tag{2}
\]
Reference: R. M. Guralnick, W. M. Kantor, M. Kassabov and A. Lubotzky, *Presentations of finite simple groups: a computational approach*, J. Eur. Math. Soc. 13 (2011), 391–458, §3 equation (3.1), printed p.397, https://ems.press/content/serial-article-files/31768#page=7. Their generators \((i,n+1,n+2)\) simply relabel to ours, since cyclic rotations do not change a 3-cycle. They credit Carmichael 1923. Applying (2) yields \(\sigma:A_n\to G,\ (1\,2\,i)\mapsto y_i\). Since \(\pi(y_i)=(1\,2\,i)\), we have \(\pi\sigma=\mathrm{id}_{A_n}\).

**4. Every original generator lies in its image.** First consider a double transposition \(h=(ab)(cd)\). Choose an 8-element set \(S\supseteq \{1,2,a,b,c,d\}\), possible since there are at most six distinct letters. By the same Carmichael presentation on the alphabet \(S\), the actual \(A(S)\) is generated by \((1\,2\,i)\) for \(i\in S\setminus\{1,2\}\). Thus (1) makes \(\sigma\) restricted to \(A(S)\) equal to \(\iota_S\) on the generators and hence throughout \(A(S)\). We obtain \(\sigma(h)=\iota_S(h)=x_h\).

An arbitrary nonidentity involution \(h\in A_n\) is a product of an even number \(2r\ge2\) of pairwise disjoint transpositions. Group them into \(r\) double transpositions \(d_1,\ldots,d_r\). Their supports are mutually disjoint. Every nonempty partial product is a nonidentity involution, distinct from the next double transposition, and commutes with it. Therefore the original defining relations applied successively give
\[
x_h=\prod_{k=1}^r x_{d_k}
=\prod_{k=1}^r \sigma(d_k)=\sigma(h).
\]
There is no truncation or assumption on the rank of \(h\).

Consequently the composite \(\sigma\pi\) fixes **every generator of the exact original solution group** \(G\); hence it is its identity. Together with \(\pi\sigma=\mathrm{id}\), this proves the canonical isomorphism
\[
\boxed{\Gamma(M_{A_n},0)\ \overset{x_h\mapsto h}{\cong}\ A_n
\qquad(n\ge8).}
\]

**5. Graph consequence.** Their Theorem 5.2 identifies \(Qut(G'(M,b))\) with the dual of the exact homogeneous solution group for any \(b\). Hence, for their actual uncolored finite graph \(G'(M_{A_n},b)\) and all \(n\ge8\), the quantum automorphism algebra is \(C^*(A_n)\), complex dimension \(n!/2\). Their \(n=7\) computation gives the one smaller triple-cover exception. Classical asymmetry was already proved in their Theorem 6.8, and is not claimed as a new result. This completely settles the specific uniform family and all finiteness cases in Remark 6.9; it does not assert arbitrary finite groups are solution groups.

Independently audited twice. The published A8 base is credited and native Lean verification remains pending.
