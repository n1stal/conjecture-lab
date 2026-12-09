# All nontrivial prime-order circulant graphs have no quantum symmetry

## Complete resolution of Marashdeh's Capture Conjectures 9.1/9.3 and Question 9.5

**Jaime Nistal · Conjecture Lab · AI-assisted research with OpenAI Codex**  
**Released 9 December 2026.** Mathematical proof and original scope independently adversarially audited by three reviewers; novelty is provisional, not externally peer reviewed. Native Lean verification is pending. Uniform proof in all prime orders, not finite verification or a fixed-type threshold.

### Exact problem, chronology, and novelty

Mohammad F. Marashdeh, *Two-basepoint Terwilliger algebras and the quantum symmetry of prime-order circulants*, arXiv:2609.00462v1, 31 August 2026, https://arxiv.org/pdf/2609.00462v1, poses:
* Conjecture G / Conj9.1 (printed pp.19–20, PDF lines1451–1454): for every prime p≥5 and proper subgroup E≤F_p^× with −1∈E, at least one point mass other than δ_0,δ_1 belongs to the reachable module R(0,1).
* Conj9.3 (p.21, lines1521–1524): the specific midpoint δ_(2^{-1}) belongs to R(0,1) for all these p,E.
* Q9.5 (p.21, lines1537–1544): is the actual two-basepoint Terwilliger *-algebra T(0,1) equal to M_p(C) for every proper E?

We prove the strongest of these, Q9.5, with the **smaller actual module** W(0,1)=C^p (indeed T(0,1)δ_0=C^p), hence both capture conjectures follow by source Lemma5.2. The exact graph-rigidity implication is source Theorem4.7, not an assumption. We also give a self-contained version of that implication below via the actual graph adjacency and ordered magic-unitary tensor operations.

This resolves the all-prime quantum rigidity classification for all vertex-transitive ordinary graphs: for prime p≥5, a vertex-transitive p-vertex graph has genuine quantum symmetry iff it is complete or edgeless. In particular every classical prime-order Paley graph is quantum rigid. This is precisely the longstanding **prime** range of the Banica–Bichon–Chenevier/Chassaniol question, not the distinct composite-order or non-vertex-transitive question. Primary earliest exact broader-type question is Arthur Chassaniol, *Study of quantum symmetries for vertex-transitive graphs using intertwiner spaces*, arXiv:1904.00455v1 (31 March 2019), p.18 lines1511–1514: after types4,6,8 other than complete graphs he explicitly asks if this holds for larger type. Banica–Bichon–Chenevier, *Graphs having no quantum symmetry*, Ann. Inst. Fourier 57 (2007), 955–971, DOI10.5802/aif.2282, Thm5.3 established p>6^{φ(k)} (k multiplier group size), leaving the dense range unresolved. We credit that prior theorem, Chassaniol's finite types, Schmidt 2020, and Marashdeh's 2026 improved quadratic threshold and exact p≤250 check. We do not claim a different unresolved prime quantum-transitive implies vertex-transitive assertion.

Expanded prior screening: exact authors/title/Conjectures9.1,9.3/Q9.5, harmonic capture midpoint, two-basepoint algebra plus modular characteristic-p derivative, all-prime circulant quantum rigidity and Paley graphs, current registry searches (Conjectures.io/Hexagon/Palomar/LTS/TrureTuring), LAIF arXiv:2612.01141v1 (no Marashdeh; circulant hits unrelated antidistinguishability). Recent Ideosphere paper *Paley graphs of capture depth seven* extends finite modular checks to p≤1621 and proposes depth growth; it does NOT prove full capture. Recent Banica–Fable Hexagon2611.00305v1 (Nov2026) explicitly still expects the prime classification and proves a different general bound |A|≥k²m plus broader composite-order conjectures. Primary 2026 Marashdeh remains v1, no matching all-prime proof found. Novelty provisional; no claim that bounded-depth estimates are solved (this proof depth increases with k).

## 1. Exact arithmetic algebra

Fix a prime p≥5. Let F=F_p, E a proper multiplicative subgroup of F^× containing −1, k=|E|, r=(p−1)/k. Thus 2≤k≤(p−1)/2 and r≥2. Write C_0={0} and C_s=c_s E, s=1,...,r, for all distinct multiplicative cosets. Define the actual integer p×p matrices
\[
(T_s)_{x,y}=[x-y\in C_s],\qquad
(P_{a,s})_{x,y}=\delta_{xy}[x-a\in C_s].
\]
Here a∈{0,1}, s=0,...,r, x,y∈F. The T_s are convolution class matrices (T_0=I), and P_{a,s} are exactly the dual diagonal idempotents at basepoint a. Because −1∈E, every T_s is real symmetric, as is every P; this is the exact set of generators of source Def4.1, p.7 lines452–474 (his E^*_s(a) equals our P_{a,s}). Write T_C=T(0,1) for their complex unital algebra. The source's W(0,1)=T_C δ_0+T_C δ_1, and his Def5.1 reachable R contains W by Lemma5.2 (lines730–740).

We will show T_C δ_0=C^p. Consider the same integer matrices reduced entrywise modulo p in M_p(F); let T_F be the unital F-algebra they generate. Every element of T_F is an F-linear combination of finite words in these matrices; each such word has a literal integral lift using the identical ordered product of original integer matrices. Therefore if T_F δ_0=F^p, then T_C δ_0=C^p: choose p linearly independent word vectors over F (a basis can be chosen from the spanning word family) and lift those words to integer columns. Their determinant is nonzero modulo p, hence a nonzero integer, so the columns are a complex basis. This is why modular rank is a valid direction of implication; we do not assume modular relations lift coefficientwise.

## 2. Realize all finite-field functions as low-degree polynomials

Identify F^p with the vector space F^F of functions F→F. Evaluation identifies F^F with the polynomial space F[X]_{<p} of polynomials of degree at most p−1: a nonzero such polynomial cannot have p roots, so evaluation is injective, and both spaces have dimension p. Every function therefore has a unique polynomial representative.

Let D be the ordinary formal derivative operator on this degree-bounded polynomial space, transferred by evaluation to an F-linear map on functions. No derivative on arbitrary residue classes of the quotient ring is assumed: use the unique representative of degree<p. It is nilpotent D^p=0. For a∈F, the actual translation operator τ_a f(x)=f(x+a) is exactly
\[
\tau_a=\sum_{j=0}^{p-1}\frac{a^j}{j!}D^j,
\tag{1}
\]
by finite Taylor expansion of polynomials of degree<p; every factorial j! is invertible in F. This is an identity of actual p×p F-matrices in the function coordinate model.

The class convolution T_s acts by f(x)↦Σ_{h∈C_s}f(x−h), which equals Σ_{h∈C_s}τ_h f(x) because −C_s=C_s. For s≥1 write C_s=c_sE. The multiplicative subgroup E consists of all the k-th roots of unity in F; since F^× cyclic, the exact power sums are
\[
\sum_{e\in E} e^j = \begin{cases} k,& k\mid j,\\0,&k\nmid j.\end{cases}
\]
(The case j=0 included.) Thus combining (1) gives
\[
T_s=k I+k\sum_{j=1}^{r} \frac{(c_s^k)^j}{(jk)!}D^{jk}.
\tag{2}
\]
All scalar coefficients lie in F and k≠0. The r numbers u_s=c_s^k are distinct nonzero elements of F: c_s^k=c_t^k iff c_s/c_t∈E, the same coset. The r×r matrix (u_s^j)_{s=1,...,r;j=1,...,r} is invertible, since its determinant is the ordinary Vandermonde determinant for powers0,...,r−1 times ∏_s u_s, all factors nonzero. Each (jk)! with jk≤p−1 is invertible. Hence the r equations (2), after subtracting kI, yield every D^{jk} as an F-linear combination of I,T_1,...,T_r. In particular
\[
D^k\in T_F.\tag{3}
\]
This step includes j=r with jk=p−1, for which u_s^r=1; subtracting the constant I term first makes the r-column Vandermonde valid even then.

The dual diagonal generators realize multiplication operators by X^k and (X−1)^k on F^F. Indeed x^k is constant c_s^k on C_s, zero at x=0 (k≥1), so M_{X^k}=Σ_{s≥1}c_s^k P_{0,s}. Likewise M_{(X−1)^k}=Σ_{s≥1}c_s^k P_{1,s}. Their difference realizes multiplication by
\[
g(X)=(X-1)^k-X^k .
\tag{4}
\]
Its ordinary polynomial degree is k−1 with leading coefficient −k≠0 in F. These multiplication operators act pointwise on functions; when their polynomial product degree stays below p, no reduction modulo X^p−X occurs, which is exactly the degree control used next.

## 3. A full degree ladder, valid even for dense Paley groups

Let U=T_F δ_0⊆F^p. This is the actual cyclic module, invariant under all the above operators. The sum of all T_s is the all-ones matrix J (their difference-set classes partition F), hence Jδ_0=1, the constant polynomial. Thus 1∈U. By (4), g=M_g1∈U has leading degree k−1.

If f∈U has unique polynomial representative of degree d with 1≤d≤k−1, then g f has ordinary degree d+k−1≤2k−2≤p−3, so pointwise product agrees exactly with ordinary polynomial product in the distinguished degree<p model. Apply (3):
\[
D^k(g f)\in U.
\]
Its leading coefficient is the product of the nonzero leading coefficients of g and f times the k-factor falling factorial
\[
(d+k-1)(d+k-2)\cdots d .
\]
Every factor lies between 1 and p−1, so this is nonzero in F. Its degree is exactly (d+k−1)−k=d−1. Thus starting with g, repeated use of the SAME admissible operator D^k M_g produces vectors in U whose polynomial degrees descend through k−1,k−2,...,1,0. For each d=0,...,k−1 choose one such vector f_d with exact degree d (for d=0 the original constant suffices).

Now multiply f_d by X^{qk} using M_{X^k} repeatedly. Whenever d+qk≤p−1, every intermediate product is of degree<p, hence the final unique representative has exact degree d+qk and nonzero leading coefficient. Every integer m with 0≤m≤p−1 can be written uniquely m=qk+d, 0≤d<k. Consequently U contains a polynomial vector of EACH exact degree 0,...,p−1. These p representatives are linearly independent by distinct degrees (take maximal degree in a purported dependence). Evaluation preserves this independence. Their span is all F^p. We have proved
\[
\boxed{T_F\delta_0=F^p.}\tag{5}
\]
No argument uses k small compared to sqrt(p); the only used inequality 2k−2<p follows from proper E, and is sharp enough also when k=(p−1)/2 (Paley). This is an unbounded-depth argument.

By the determinant lift in §1, (5) gives
\[
\boxed{T_C\delta_0=C^p,\qquad W(0,1)=C^p.}\tag{6}
\]
Thus every point mass, in particular the distinguished harmonic midpoint δ_(2^{-1}), lies already in the smaller W, hence in R. This proves Conj9.1 and 9.3 throughout their exact quantifiers.

## 4. The full algebra, not just its module

The complex algebra T_C is a *-algebra because all its original generators are real symmetric. It contains P_{0,0}=δ_0 δ_0^* by definition. For each x∈F use (6) to choose A_x∈T_C with A_xδ_0=δ_x. For every x,y, the literal rank-one matrix unit is
\[
A_x P_{0,0} A_y^*=(A_xδ_0)(A_yδ_0)^*=δ_xδ_y^*\in T_C.
\]
These span M_p(C), so
\[
\boxed{T(0,1)=M_p(C).}\tag{7}
\]
This answers the source's Q9.5 affirmatively. It additionally implies any irreducible-module formulation for the full two-basepoint algebra, without asserting a fixed convolution depth bound.

## 5. Exact connection to the quantum automorphism group of every prime-order circulant

The direct prior bridge is Marashdeh Theorem4.7, p.9 lines696–710: for p≥5 and proper multiplier E with −1∈E, if W(0,1)=C^p then every circulant p-graph with multiplier group E has no quantum symmetry, i.e. A(X) is commutative and Qut(X)=Aut(X). Equation (6) is exactly his original stronger hypothesis, not merely a surrogate reachable module. This alone proves the graph theorem. For completeness here is a self-contained derivation of the bridge, using his established ordered-intertwiner mechanism and the arithmetic fullness just proved.

Let X=Cay(F,S) be an ordinary undirected nontrivial circulant on p vertices with connection set ∅≠S⊊F^× and S=−S. Its multiplier E={u∈F^×:uS=S} is a subgroup, contains −1 and is proper: if E=F^×, transitivity on F^× and S nonempty force S=F^×, the complete graph. Thus earlier arithmetic applies.

**Class matrices really intertwine the graph magic action.** Let ω be a primitive p-th complex root of unity. The ordinary characters x↦ω^{mx}, m∈F, are a joint eigenbasis for all circulant matrices. The graph adjacency eigenvalue on this character is λ_m=Σ_{s∈S}ω^{ms} (since −S=S). For nonzero m,n, λ_m=λ_n is equivalent to mS=nS: their difference is the evaluation at ω of an integer polynomial of degrees 0,...,p−1 with constant coefficient zero. Since the minimal polynomial Φ_p=1+X+...+X^{p−1} is irreducible of degree p−1, that difference polynomial can vanish only if it is a scalar multiple of Φ_p; its zero constant coefficient forces the scalar zero, giving equality of the indicator coefficients of mS,nS. Conversely equality of sets gives equality of sums. Also λ_0=|S| is distinct from λ_m for m≠0, since a nonempty sum of unit complex numbers can equal its number of terms only when each equals1, impossible as all s∈S nonzero. Hence the ordinary adjacency's eigenvalue classes are exactly {0} and the multiplicative E-cosets in frequency. Each class adjacency T_s has eigenvalues Σ_{h∈C_s}ω^{mh}, constant on those same frequency classes. Finite scalar polynomial interpolation therefore expresses every T_s as a polynomial in the actual adjacency. In particular for the universal magic matrix u of Qut(X), A_Xu=uA_X implies T_su=uT_s for each s. This is the source's spectral separation and class-intertwiner lemma.

**Ordered tensor maps.** Put H=C^F with basis e_x=δ_x. Use the usual maps η:C→H, 1↦Σ_x e_x, η^*:H→C summing coordinates; copy c:H→H⊗H, e_x↦e_x⊗e_x; and merge m:H⊗H→H, m(e_x⊗e_y)=δ_{xy}e_x. (The symbol c here denotes the map, not coset representatives.) They are intertwiners of ordered powers of the quantum magic matrix: copy by column orthogonality, merge by row orthogonality, η and η* by row/col sums. For a tensor power, the coefficient is the product of the u entries IN THE GIVEN ORDER; if two scalar maps intertwine, then their compositions, linear combinations (same type), and ordered tensor products do too, by direct expansion moving only complex scalars. We do not assume a flip intertwiner. All T_s are scalar intertwiners by the preceding spectral computation, and J=Σ_s T_s. Write m_3=m(m⊗id).

For every fixed distinct pair (a,b), every vector in the complex module W(a,b)=T(a,b)δ_a+T(a,b)δ_b is the value at e_a⊗e_b of an actual scalar intertwiner F:H⊗H→H constructed from these maps, with no flip. Indeed the projections to first and second input are id⊗η*, η*⊗id. Postcomposing with T_s realizes class convolution. Suppose F has value v at e_a⊗e_b. Applying a dual projector P_{a,s} to that value is realized by
\[
m_3 (T_s\otimes id\otimes J)(id\otimes F\otimes id)(c\otimes c).
\]
On e_a⊗e_b the copies make four wires a,a,b,b; F collapses the middle two to v; T_s on a yields the class indicator centered at a and J on b yields constant1; merge multiplies the three pointwise. This is exactly P_{a,s}v. Similarly P_{b,s} realized by the same composition with J on first and T_s on third. Induction on generator words and linear combinations realizes every W-vector. Every such constructed map also intertwines the usual tensor powers of every ordinary affine permutation σ(x)=a+e x with e∈E, since these permutations preserve all difference classes, hence commute T_s, and the copy/merge/unit maps are natural for permutations. This is a concrete restatement of the source's Lemmas4.3,4.5 with actual magic relations.

The same arithmetic module is full for every distinct pair (a,b), since the affine bijection F→F mapping 0→a and1→b conjugates the full SET of class matrices (permuting cosets) and dual projectors, not necessarily the particular graph adjacency. Thus it transports W(0,1) to W(a,b). In particular W(0,c_s)=H for every nonzero coset representative c_s.

For each class s≥1 and each t∈F, choose an intertwiner F_{s,t}:H⊗H→H with F_{s,t}(e_0⊗e_{c_s})=e_{t c_s}, using fullness. It is built by the just-described maps, so ordinary affine equivariance under F⋊E holds. If (a,b) has b−a∈C_s, then b−a=e c_s for some e∈E. Apply σ(z)=a+e z to the base input: equivariance gives
\[
F_{s,t}(e_a\otimes e_b)=e_{a+t(b-a)}.
\]
To restrict input pairs to their proper difference class, define scalar intertwiner
\[
G_s=(id\otimes m)(id\otimes T_s\otimes id)(c\otimes id).
\]
On e_a⊗e_b it is precisely the diagonal projection with indicator [b−a∈C_s] (including s=0). Therefore
\[
F_t=(id\otimes\eta^*)G_0+\sum_{s=1}^r F_{s,t}G_s
\]
is a genuine intertwiner with simple formula on ALL input pairs
\[
F_t(e_a\otimes e_b)=e_{(1-t)a+t b}
\tag{8}
\]
(the equal-input case yields e_a). No global affine automorphism between different cosets was assumed quantum; the explicit restrictions combine the classwise maps.

Finally construct the ACTUAL tensor flip via these ordered maps:
\[
\Sigma=(F_2\otimes F_{-1})(id\otimes(cF_{1/2})\otimes id)(c\otimes c).
\tag{9}
\]
Indeed starting from e_a⊗e_b, the four wires are a,a,b,b. The middle map takes the middle pair to their midpoint w=(a+b)/2 and duplicates it, making wires a,w,w,b. Then F_2(a,w)=2w−a=b and F_{−1}(w,b)=2w−b=a by (8); output e_b⊗e_a. Division by2 is legitimate for odd prime. Thus (9) equals the literal flip, and is an intertwiner without presupposing any noncommutative commuting relation. Equating coefficients of its intertwiner identity on u^{⊗2} gives u_{i,a}u_{j,b}=u_{j,b}u_{i,a} for every i,j,a,b. Hence every generating u entry commutes with every other, so the full universal quantum automorphism algebra is the ordinary C(Aut(X)). This independently verifies the graph implication in source Thm4.7 and credits its method, not a stand-in.

## 6. Complete statement for vertex-transitive prime graphs and original scope

A finite vertex-transitive ordinary graph on p prime vertices has a transitive finite automorphism group of order divisible by p by orbit-stabilizer. Cauchy's elementary theorem supplies a permutation of order p, which on p vertices must be a p-cycle. Relabel around it, and the graph is a circulant on F_p. Thus every noncomplete, nonempty such graph is rigid by §5. Complete and edgeless graphs have Qut=S_p^+; for any p≥5 their universal magic algebra is noncommutative by the standard block example diag([[P,1−P],[1−P,P]],[[Q,1−Q],[1−Q,Q]],I_{p−4}) with two noncommuting projections P,Q in M_2(C), and the ordinary adjacency J−I or 0 commutes with all magic matrices. Hence those two graphs are exactly the nonrigid vertex-transitive prime graphs.

For prime-order Paley graphs P_p with p≡1 mod4, E=(F_p^×)^2 proper and containing −1, so this includes every such p without a bound. Prime powers with composite order are a separate problem, not asserted. The original all larger prime type question of Chassaniol 2019 is answered; the earlier fixed-type asymptotic theorem of Banica–Bichon–Chenevier 2007 is credited rather than re-claimed. The exact 2026 Marashdeh Conj9.1/9.3 AND Q9.5 are completely resolved at their strongest two-point module level.

End. Native Lean verification is pending; no numerical computation is required.