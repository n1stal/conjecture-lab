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

## PSL(2,q) perfect homogeneous solution groups — full DRS Remark 6.10

## 1. Exact scope and prior work

J. van Dobben de Bruyn, D. E. Roberson, S. Schmidt, Asymmetric graphs with quantum symmetry, Proc. London Math. Soc. 131 (2025), e70098, DOI 10.1112/plms.70098, https://londmathsoc.onlinelibrary.wiley.com/doi/full/10.1112/plms.70098 (preprint arXiv:2311.04889, November 2023). Definition 6.1 and Proposition 6.2 define the exact binary matrix M_H: columns the nonidentity involutions h of H, and rows all mutually commuting distinct triples (h,k,hk). The homogeneous solution group has generators x_h, x_h²=1, commutation for commuting h,k, and x_h x_k x_hk=1 on each such triple.

Remark 6.10 (primary HTML lines 734–735) reports five Mathieu cases and explicitly suggests perfectness for the PSL(2,q) family for EVERY odd prime power q≥19, tested up to q=349. Their actual GAP code (PSL2q.g) is https://github.com/quantum-graph-theory/trivial-Aut-nontrivial-Qut. We prove the full infinite PSL family, not merely more computed fields. The exact graph construction and consequence are Theorem 5.2, Lemma 2.8: G'(M_H,b) is a finite uncolored graph, classically asymmetric and quantum symmetric when the homogeneous solution group is nontrivial perfect. We do NOT identify the PSL solution groups with PSL(2,q), or prove they are finite; those are stronger questions. This complements the separate A_n canonical-isomorphism theorem resolving their Remark 6.9.

Exact title/author/Remark6.10/PSL2 solution group searches found original paper and finite GAP script, not an all-q proof. The recent 2026 JGT paper Automorphism Groups of the PSL2(q) Commuting Involution Graphs (10.1515/jgth-2025-0143) addresses a different graph-automorphism problem, not mod2 Klein triple incidence. Indexed Conjectures.io, Palomar/Delphi, LTS, TrureTuring, LAIF searches returned no exact prior full result. Provisional priority, not exhaustive registry access.

**Theorem.** For every odd prime power q≥19, M_{PSL(2,q)} has full column rank over F2. Hence Γ(M,0) is nontrivial perfect, and the actual graphs G'(M,b) for all b are asymmetric with nontrivial quantum symmetry.

Exact residual checker [psl2-perfectness-certificate.js](psl2-perfectness-certificate.js) (91 lines, 4680B). The largest residual field q=14641 is handled by 3 multiplier passes on (q−1)/2 labels, not enumerating the group or huge incidence matrices.

## 2. Actual involution coordinates and Fourier equations

Let F=F_q, p=char F odd, D=F^{×2}, N=|D|=(q−1)/2, ε=η(−1) for quadratic character η with η(0)=0. Use K=algebraic closure of F2 for solution values.

Every nonidentity involution in PSL2(F) is represented by T∈SL2(F) with T²=−I, trace0, unique up to sign: lift has square ±I, and square I means diagonalizable (p odd) with eigenvalues ±1, so det1 implies ±I. Trace0/det1 gives square−I by Cayley-Hamilton. For nonzero lower-left entry c, parameterize uniquely by x=c²∈D and t∈F:
  T(c,t)=[[ct,−ct²−1/c],[c,−ct]].
Changing c sign negates T. All these are actual involutions. If ε=1 choose i0²=−1. The remaining ones are T∞(t)=[[i0,−2i0 t],[0,−i0]] for t∈F. If ε=−1 there are none with c=0.

Conjugation by [[1,s],[0,1]] simultaneously shifts t→t+s on every fiber (including ∞). The K-vector space of functions f on actual involutions satisfying all original triple equations is translation invariant. Since additive F has odd order q, Fourier projection over K splits it into modes
  f(x,t)=A_x χλ(t), χλ(t)=ζ^{Tr(λt)},
where ζ primitive p-th root in K, λ∈F, Tr absolute trace F→Fp. The ∞ fiber has A∞ analogously. All projections are again solutions, since they are linear combinations of translates. Suffices to kill every mode.

PGL2 conjugation by diag(ρ,1) for arbitrary ρ∈F× sends (x,t)→(x/ρ²,ρt) (and ∞,t→∞,ρt). It is an actual automorphism of PSL2, preserves all relations, and makes all nonzero additive modes equivalent. In extension fields suffice λ=1. In prime fields existence of any nonzero mode implies existence in every nonzero λ.

For x,y,z∈D, x+y+z=0, choose c²=x,d²=y,e²=z and δ=e/(cd). Direct matrix multiplication shows T(c,0) anticommutes with T(d,±δ): anticommutator is scalar −cdδ²−(d/c+c/d)=0. Their product has lower-left ±e, top-left −d/c; hence t3=∓d/(ce). In PSL2 the first two are distinct commuting involutions; product is the third. The two actual triples force
  A_x+χλ(δ)A_y+χλ(−d/(ce))A_z=0,
  A_x+χλ(−δ)A_y+χλ(d/(ce))A_z=0.                     (1)
Even if some labels x,y,z coincide, the actual involutions are distinct: δ,t3,δ−t3 all nonzero. We do not need classify the other triples.

Put Sλ(u)=χλ(u)+χλ(−u) in K, zero iff Tr(λu)=0 (p odd). Eliminating A_z from (1) gives
  Sλ(α_y) A_x = Sλ(α_x) A_y,                        (2)
where α_x=c/(de), α_y=d/(ce), α_z=e/(cd). Indeed δ−t3=(e²+d²)/(cde)=−c/(de) and Sλ even. These coefficients satisfy α_x+α_y+α_z=0 and α_yα_z=1/x. Root signs have no effect on (2).

If ε=1 the actual commuting triple T∞(t),T(c,t), product T(i0 c,t), forces
  A∞+A_x+A_{−x}=0.                                  (3)
Once all finite coefficients vanish, so does A∞; hence any nonzero mode has nonzero finite part.

## 3. Trivial additive mode

For λ=0 equation (1) is
  A_x+A_y+A_z=0 for x,y,z∈D and x+y+z=0.              (4)
For q≥191, any prescribed quadratic signs ±1 of at most four distinct linear forms t−a_i can be realized away from roots. By standard quadratic Weil bound, expand 2^{-k}∏(1+s_i η(t−a_i)): constant q, singleton sum0, pairs sum−1, each j≥3 squarefree polynomial sum bounded by (j−1)√q. Root weights ≤1/2, so for k=4 the valid number ≥(q−6−11√q)/16−2>0; lower k has smaller errors. Reference classical Weil (1948), also precise statement Appendix A.1 in https://www.cambridge.org/core/journals/forum-of-mathematics-sigma/article/subgraphs-of-the-projective-norm-graph/0E40F7783A6A1E41E4D7285DCEDB6DDB. Duplicated roots with same sign are merged.

Define B(h)=A_x+A_{x+h} for some x,x+h∈D (two signs). Independent of x: if h≠0 and distinct x,x' both suitable, choose t with η(t)=η(t+h)=ε and η(t−x)=η(t−x')=1. Roots 0,−h,x,x' distinct by nonzero endpoints. Then −t,−t−h,t−x,t−x' are squares. Applying (4) on (x,−t,t−x),(x+h,−t−h,t−x) gives B(h)=A_{−t}+A_{−t−h}, likewise for x'. h=0 or x=x' tautological. Choose x,x+h,x+h+k all D (three signs) to get B(h+k)=B(h)+B(k). Odd additive group F to exponent2 group K gives B=0, so A constant on D.

The conic a²+b²=−1 has q−ε affine points (standard quadratic sum for nonzero constant), 4 axis points if ε=1 and none if ε=−1. Divide nonzero-coordinate count by4 to obtain
  L={r∈D:−1−r∈D}, |L|=(q−5)/4 if ε=1, (q+1)/4 if ε=−1.   (5)
Triple in (4) thus exists; constant A must be zero since 3=1 in K. For q<191 actual F2 row elimination in finite checker shows rank N for equation (4), in all 42 requisite fields. Rank unchanged in K. Equation (3) kills ∞.

## 4. Multiplicative graph expansion

Putting x=c², r=a²∈L, b²=−1−r, y=rx, z=c²b² in (2) gives
  Sλ(a/(cb)) A_x = Sλ(1/(cab)) A_{rx}.                (6)
The multiplier graph with arcs x→rx for all r∈L is symmetric (r^{-1}∈L), d0=|L| regular counting any loop once. Nontrivial complex eigenvalues have absolute value ≤√q: they are sums of nontrivial multiplicative characters μ on D over L. Extend μ to ν on F×. Both ν,νη nontrivial, and eigenvalue is ∑_{r≠0,−1}ν(r)(1+η(r))(1+η(−1−r))/4. Two untwisted sums have absolute value1, two twisted are unit factors times Jacobi sums bounded by √q. The standard Jacobi bound follows elementary |G(χ)|=√q and product formula J(χ,ψ)G(χψ)=G(χ)G(ψ), with product-trivial J(χ,χ^{-1})=−χ(−1). Thus (2+2√q)/4≤√q. For U⊂D, |U|≤N/2, the centered indicator spectral bound gives at least
  (d0−√q)|U|(1−|U|/N) ≥ (d0−√q)|U|/2                (7)
oriented cross-cut edges.

In any nonzero mode call an edge good when both Sλ coefficients in (6) nonzero; amplitudes vanish together across it. If Sλ(α_x)=0 and Sλ(α_y)≠0, (2) kills A_x, and reverse zero pattern kills A_y. One killed vertex in a connected good graph forces all amplitudes zero.

## 5. All prime fields: inconsistent multiplier four-cycle

For q=p prime every nonzero λ has Sλ(u)≠0 for u≠0. Thus all multiplier edges good, and for p≥257 d0>√p, hence connected by (7). If one mode survives, every finite coefficient nonzero. PGL2 scaling ensures the same for EACH nonzero λ.

Choose nonzero a,b,d,e with a²+b²=d²+e²=−1. Both paths 1→a²→a²d² and 1→d²→a²d² in multiplier graph must yield same product ratios (6). Cross multiplication gives
  Sλ(a/b) Sλ(d/(ae)) Sλ(1/(de)) Sλ(1/(adb))
  =Sλ(d/e) Sλ(a/(db)) Sλ(1/(ab)) Sλ(1/(ade)).         (8)
This holds for every nonzero λ if modes survive and trivially λ0 (all S0=0). Fourier inversion on K[F_add] (odd q) makes it an identity in characteristic-two additive group algebra with S(u) replaced by [u]+[−u]. Multiplication of every argument by common nonzero adbe is an additive automorphism, yielding forced equality of fourfold products with argument tuples
   left: (a² d e, d² b, a b, e)
   right: (a d² b, a² e, d e, b).                     (9)

There is a parity contradiction for each p≥257: choose fixed a,b with A=a²≠±1 (|L|>2). Vary d over at least (p−5)/2 nonzero choices with d²+e²=−1 some nonzero e, by (5). All-plus left sum is (A d+1)e+(d²+a)b. Its equality to a signed right sum for signs εj∈{−1,1} implies
  ((A−ε3)d+(1−ε2 A))e + b((1−ε1 a)d²+a−ε4)=0.
Squaring and substituting e²=−1−d² yields polynomial in d degree≤4, not identically zero: first linear factor nonzero (A≠±1), its square times −1−d² has odd multiplicity at either algebraic root of d²+1, whereas other square has even multiplicity or is zero. Each of 16 right choices excludes ≤4 d. Equality with a different left signed sum is equivalent (p odd) to vanishing of nonempty subset sum, i.e.
  (η1 A d+η4)e + b(η2 d²+η3 a)=0, ηj∈{0,1} not all zero.
Again same odd multiplicity argument when first factor nonzero; otherwise second polynomial nonzero degree≤2. Each of 15 subsets excludes ≤4. Total ≤124 d excluded. Since (p−5)/2>124 for p≥257, a good d exists (either sign e). All-plus left sum occurs exactly once left and never right, giving unequal group algebra coefficients. Contradiction.

For prime fields 19≤p≤253 checker verifies gcd1 of multiplier exponents (connectivity) and finds concrete pairs (a,b),(d,e) violating (9) by XOR parity of 16 signed sums on each side. All 47 primes pass.

## 6. Extension fields: large characteristic by expansion and one killed vertex

Now q=p^f, f≥2. Via PGL2 take λ=1, so zero signs determined by Tr. At fixed x put v=α_y,w=α_z,u=α_x. All nonzero with u=−v−w and vw=1/x; y=xv/u. Thus y determined by v up to ±. Tracezero v removes at most (q/p−1)/2 arcs, since trace kernel cardinality q/p. For tracezero nonzero u each v solves quadratic v²+uv+1/x=0, at most2 roots, and simultaneous sign pairing gives ≤q/p−1 more arcs. Total loss ≤3(q/p−1)/2 per vertex. Good graph remains symmetric; this counts loops too.

For p≥17,q≥p² or p=13,q≥13^4 we have
  (q−5)/4−√q>3q/p.                                  (10)
Writing s=√q, difference is s²(1/4−3/p)−s−5/4, increasing for s≥p if p≥17, evaluated at p gives p(p−16)/4−5/4>0. For p13 it is increasing and positive at s=169. By (7) and deletion bound the good graph connected.

|L|>p−1 in these ranges, so choose r∈L outside Fp. Nondegenerate trace pairing says some nonzero u with Tr(u)=0 but Tr(ru)≠0, since annihilator of ker Tr is Fp·1. Choose a²=r,b²=−1−r,c=1/(u a b). In (6) α_x=u, α_y=ru, killing A_{c²}. All others vanish by connectivity.

## 7. Extension fields: small characteristic high powers via Bombieri–Weil trace count

It remains p∈{3,5,7,11,13} (p13 high powers done above). Fix arbitrary x∈D, k=1/x nonzero square. It suffices to find v∈F× with
  −(v²+k) nonzero square, Tr(v+k/v)=0, Tr(v)≠0.       (11)
Indeed put w=k/v, u=−v−w, nonzero. Then v/u=−v²/(v²+k) square by condition, w/u square since v/w=v²/k square. Set y=xv/u,z=xw/u, squares with x+y+z=0. Since xyz=x³vw/u²=x²/u², the triple's α_x=x/√(xyz), α_y=y/√(xyz), α_z=z/√(xyz) equal simultaneously ±u,±v,±w. Thus S(α_x)=0 and S(α_y)≠0, kills precisely A_x.

Count witnesses (11) on smooth projective genus0 conic C: V²+T²=−k Z². Let E be affine rational points (v,t) with v≠0, |E|≥q−3 from q−ε affine conic count and at most 2 v=0. For complex ψ(z)=exp(2π i Tr(z)/p), for every (a,b)∈Fp² nonzero
  |∑_{(v,t)∈E} ψ(a v+b k/v)| ≤ 6√q.                 (12)
Use exact classical Bombieri bound (E. Bombieri, On Exponential Sums in Finite Fields, Amer. J. Math.88 (1966),71–105, DOI 10.2307/2373048, Theorem5; explicit statement also Theorem5 in https://www.mdpi.com/2227-7390/4/2/32). For smooth complete geometrically irreducible genus g curve, non-Artin-Schreier function has sum on rational points excluding poles bounded by (2g−2+r+deg pole divisor)√q, r geometric pole count. Here v has two distinct simple poles at infinity over algebraic closure (V²+T²=0,Z=0,V≠0), and two distinct simple zeros at v=0 (k≠0,p odd). If a,b nonzero function has four simple poles, bound6√q. If only one nonzero, two simple poles and bound2√q; extra E exclusions ≤2 rational points preserve ≤6√q. Nonconstant function with a simple pole cannot be h^p−h even geometrically, whose poles have multiplicity divisible by p. This proves (12).

Indicator of trace conditions in (11) is
  (1/p)∑_{a∈Fp} ψ(a(v+k/v)) · [1−(1/p)∑_{b∈Fp}ψ(bv)].
Expanded phases (a+b)v+a k/v have coefficient (p−1)/p² for b=0 and −1/p² otherwise; total absolute sum 2(p−1)/p<2. Constant coefficient (unique a=b=0) is (p−1)/p². By (12), number of E points satisfying trace conditions ≥(p−1)(q−3)/p²−12√q. Discard at most 2 points t=0, divide by2 for two nonzero t choices. Number of v satisfying (11) ≥
  (p−1)(q−3)/(2p²)−6√q−1.                            (13)
Positive for p3,f≥8; p5,f≥6; p7,f≥5; p11,f≥5. Verify at first q=6561,15625,16807,161051 respectively (s=√q), expression quadratic increasing thereafter. Hence (11) kills each x individually in these ranges.

Only extension q≥19 not covered by §§6–7:
  p3: 27,81,243,729,2187;
  p5: 25,125,625,3125;
  p7: 49,343,2401;
  p11: 121,1331,14641;
  p13: 169,2197.
All 17 exact checker covers via genuine propagation relations (6), no assumptions on missing relations.

## 8. Exact finite arithmetic certificate

Standalone 91-line JS noted above; Node or V8 with BigInt. JSON output all witnesses/counts. No numerical roots, random input, untrusted seed or group package. Integer Number ops exact at q≤14641; BigInt F2 bit rows.

Field construction f=1 searches primitive generator; f>1 searches monic X^f+g(X) with nonzero constant term, certifies repeated multiplication by X covers every nonzero residue class exactly once, returning to1. Thus quotient ring is field (each nonzero power of invertible X); no assumed primitive polynomial data. Digitwise field addition/subtraction, multiplicative log multiplication, square iff even log, absolute trace by Frobenius sum. Asserts count (5) and trace-zero cardinality.

Trivial-mode rows xor of 3 bit labels x,y,z=−x−y all squares, repeats cancel as (4). 35 primes from19 to181, 7 extensions q<191 (25,27,49,81,121,125,169), all full rank N. 
Prime nonzero: gcd multiplier exponent1, actual cycle pair computed by signed-support parity products (9). All 47 primes 19..253. q19 example a=8,b=7,d=e=16; q251 a=6,b=163,d=36,e=65. No particular primitive p-th root assumed.
Extension nonzero: generator g, x=g^{2i}, r=g^{2j}, b=g^h (b²=−1−r). Equation (6) arguments have exponents j−i−h, −i−j−h. Trace flags exact from exponent modulo q−1. For each processed multiplier j all i tested; both nonzero signs union x,y; exactly one zero kills correct vertex; killed flags OR on union. If all vertices have killed representative, equations (6) force all A_x=0. Subset of relations suffices since all used are actual. Replayed q:number passes: 27:3,81:4,243:4,729:5,2187:5,25:3,125:2,625:4,3125:3,49:3,343:2,2401:3,121:3,1331:3,14641:3,169:3,2197:2. All forced zero. Entire checker <0.4 sec hosted V8.

## 9. Conclusion

Every Fourier mode of any homogeneous solution on the actual PSL2 involutions is zero. Since generators involutions, abelianization is elementary abelian2 with F2 presentation exactly original triple matrix; no nonzero F2 linear solution implies abelianization trivial. Nontriviality from well-defined evaluation into PSL2(F), sending generators to actual nonidentity involutions (indeed surjective by simplicity but unnecessary). By original Theorem5.2 and Lemma2.8, every G'(M,b) is classically asymmetric and quantum symmetric. Full PSL family Remark6.10 resolved.

Two independent mathematical and exact certificate audits passed. Native Lean verification is pending.

## Sharp full PSL2(q) perfectness classification (optional refinement of Remark6.10)

The preceding theorem proves perfectness for every odd prime power q≥19. In fact these are exactly the finite fields for which the homogeneous solution group H=PSL2(q) is perfect.

## Odd q<19
For completeness the genuine involution triples in §2 of the main note exhaust *all* commuting distinct triples after translations, not just a sufficient subset. Indeed distinct PSL2 involutions have determinant1 trace0 lifts A,B. If lifts commute, the centralizer of the nonscalar 2x2 matrix A is span(I,A) (choose a cyclic vector; commuting matrix determined by its action there). Trace0 in odd characteristic forces B multiple of A, determinant1 forces B=±A, contradiction. Thus projectively commuting distinct involutions anticommute. Two distinct ∞ involutions never anticommute: their anticommutator scalar is 2i0²=−2 ≠ 0. Every genuine triple therefore contains two finite involutions. Translate their first t to zero as §2. If their other coordinate is δ≠0, anticommutator equation gives z=−x−y=x y δ² nonzero square, and product label/coordinate exactly the ±δ equations of §2. If δ=0, x+y=0 and c,d nonzero, possible only ε=1; product has lower-left0, diagonal top-left −d/c=±i0, at translated t=0, giving exactly (3); translation recovers all. Hence finite genuine matrix M has same row span as all rows enumerated in the following tiny independent checker.

File [psl2-small-threshold-certificate.js](psl2-small-threshold-certificate.js) (57 lines). Same certified field construction as main checker; exact BigInt full actual point label rank, all actual triples from coordinate enumeration, duplicates harmless. Results q : (#involutions, rank, nullity):
3:(3,1,2), 5:(15,5,10), 7:(21,13,8), 9:(45,29,16), 11:(55,45,10), 13:(91,77,14), 17:(153,137,16). Internal additional q19 check (171,171,0). Thus all odd q<19 have positive abelianization dimension.

## Even q=2^f, f≥1
Center of SL2(F_q) is trivial, so PSL2=SL2. Every nonidentity involution is unipotent with unique eigenline in P^1(F_q); its minimal polynomial is (X+1)^2. At fixed projective line L, use coordinates sending L to infinity; all involutions in its fiber are upper-triangular [[1,b],[0,1]], b∈F_q×. A commuting involution preserves the unique eigenline of the first, so same fiber. Distinct nonzero b,c commute and product corresponds to b+c≠0. Thus the binary triple system is disjoint union of q+1 identical systems on F_q× with equations f(b)+f(c)+f(b+c)=0 for b,c distinct nonzero. Extending f(0)=0, missing cases b=c or one zero are automatic; hence solutions are all F2-linear functionals on the f-dimensional additive field, exactly f dimensions per fiber. No cross-fiber equations exist. Consequently the abelianization has dimension (q+1)f >0 for every even q.

Combining this with the main theorem, sharp threshold: Γ(M_PSL2(q),0) is perfect iff q is odd and q≥19, among every prime power q. Original conjecture only positive range; this is an optional same-paper sharpness supplement, not separate claim. No assertion of actual nonabelian group order. Two independent mathematical and exact certificate audits passed. Native Lean verification remains pending.
