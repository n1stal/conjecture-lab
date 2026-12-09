# All Sekine finite quantum groups are quantum permutation groups

**Jaime Nistal · Conjecture Lab · AI-assisted research with OpenAI Codex**  
**Released 9 December 2026.** Mathematical proof independently audited twice; novelty is provisional, not externally peer reviewed. Native Lean verification is pending.

## Exact original question

T. Banica and J. P. McCarthy, *The Frucht property in the quantum group setting*, arXiv:2106.04999v3 (October 20, 2021), Glasgow Mathematical Journal 64 (2022), 603–633, DOI 10.1017/S0017089521000380, https://arxiv.org/pdf/2106.04999v3, closing paragraph on printed p.39, lines2393–2397 explicitly leaves open whether the Sekine quantum groups for parameter \(k>3\) are quantum permutation groups at all. We prove the complete affirmative answer for every \(k\) (in particular every \(k\ge4\) asked), with a faithful ordinary finite-set action on at most \(4k\) points.

This is NOT the more general graph Frucht property (existence as the full quantum automorphism group of an ordinary graph). Their paragraph discusses two separate questions: whether these groups are quantum permutation groups and whether they satisfy Frucht, as well as whether all transitive magic representations can be classified. We answer the explicitly stated first question completely. No classification of all actions or Frucht claim is made.

We use the exact standard Sekine coproduct formulas from H. Zhang, *Idempotent states on Sekine quantum groups*, arXiv:1809.02798 (2018), published Communications in Algebra 47(10) (2019), 4095–4113, Definition 1.2 and equations (1.1), (1.2) on printed p.3, https://arxiv.org/pdf/1809.02798. The prior general characterization in Banica–Bichon–Natale, *Finite quantum groups and quantum permutation groups*, arXiv:1104.1400 (2011), Theorem 2.3, says that commutative coideal matrix coefficients generate precisely such finite quantum permutation groups. Our particular constructive proof requires no appeal to that theorem: two explicitly given commutative Hopf subalgebras and their regular magic actions already generate everything. We credit the known framework. Zhang's representation formulas and Glowacki–Hattori–Tanaka, arXiv:2402.00706 (2024) also give related subalgebras/representations; the latter is on nilpotency, not the present ordinary finite-set faithful action. No new general coideal theorem is claimed.

Expanded exact author/title/source-question and Sekine quantum permutation searches, including recent work, indexed Conjectures.io, Palomar, LTS, TrureTuring, EvidencePress, Hexagon, EulerSolve, IsItSolved, did not find the explicit all-\(k\) endpoint after the 2021 question. As always priority remains provisional. This answer is a short application of explicit known coproducts; novelty is the exact ordinary faithful magic action and closing this stated question.

## 1. Actual Sekine algebra and coproduct

Fix \(k\ge2\), with all subscripts in the additive group \(\mathbb Z_k\). Write \(\eta=\exp(2\pi i/k)\). The actual finite-dimensional Hopf C*-algebra of the Sekine quantum group is
\[
A_k=\left(\bigoplus_{i,j\in\mathbb Z_k}\mathbb C\,d_{ij}\right)\oplus M_k(\mathbb C),
\]
where \(d_{ij}\) are the pairwise orthogonal rank-one central idempotents of the scalar part, and \(e_{ab}\) are the usual matrix units of the second summand (zero in the scalar part). In particular \(d_{ij}e_{ab}=0\), \(e_{ab}e_{cd}=\delta_{bc}e_{ad}\), and \(1=\sum_{ij}d_{ij}+\sum_a e_{aa}\). The exact coproduct in Zhang Definition 1.2 is
\[
\begin{aligned}
\Delta(d_{ij})
 &=\sum_{m,n}d_{mn}\otimes d_{i-m,j-n}
    +\frac1k\sum_{m,n}\eta^{i(m-n)}e_{mn}\otimes e_{m+j,n+j},\\
\Delta(e_{ab})
 &=\sum_{m,n}\eta^{m(a-b)}d_{-m,-n}\otimes e_{a-n,b-n}
   +\sum_{m,n}\eta^{m(b-a)}e_{a-n,b-n}\otimes d_{mn}.
\end{aligned}
\tag{1}
\]
We work at the finite-dimensional algebra level; all tensor norms coincide. The counit on \(d_{ij}\) is \(\delta_{i0}\delta_{j0}\), and on every matrix unit it is zero, as also follows from (1).

## 2. Diagonal-coordinate commutative Hopf subalgebra

Define
\[
q_j=\sum_i d_{ij},\qquad E_a=e_{aa}.
\]
These \(2k\) nonzero projections are pairwise orthogonal and sum to \(1\). Their linear span is a unital copy of \(\mathbb C^{2k}\), a commutative *-subalgebra. Summing the first part of \(\Delta(d_{ij})\) over \(i\) gives \(\sum_n q_n\otimes q_{j-n}\), while the roots-of-unity sum \(\sum_i\eta^{i(m-n)}=k\delta_{mn}\) collapses the second part to \(\sum_a E_a\otimes E_{a+j}\). Setting \(a=b\) in the second line of (1) and summing over \(m\) gives the other identity. Thus exactly
\[
\begin{aligned}
\Delta(q_j)&=\sum_l q_l\otimes q_{j-l}+\sum_a E_a\otimes E_{a+j},\\
\Delta(E_j)&=\sum_l q_l\otimes E_{j+l}+\sum_l E_{j-l}\otimes q_l.
\end{aligned}
\tag{2}
\]
This is the ordinary function algebra of a dihedral group of order \(2k\), with a convention that rotates on the right. Explicitly on the set \(D_k=\mathbb Z_k\times\mathbb Z_2\) the multiplication is
\[
(a,\epsilon)(b,\delta)=\big((-1)^\delta a+b,\epsilon+\delta\big).
\]
It is associative since applying this formula twice gives the same first coordinate \((-1)^{\delta+\gamma}a+(-1)^\gamma b+c\), with identity \((0,0)\) and inverse \((a,\epsilon)^{-1}=(-(-1)^\epsilon a,\epsilon)\). Identify its point indicator \(f_{(a,0)}\) with \(q_a\), and \(f_{(a,1)}\) with \(E_a\). The four parity cases of \(\Delta(f_g)=\sum_{xy=g} f_x\otimes f_y\) are exactly (2), with correct signs for the two reflections and their product. The counit is evaluation at \((0,0)\). Hence this is an actual Hopf *-subalgebra \(C(D_k)\subseteq A_k\).

## 3. Fourier-coordinate commutative Hopf subalgebra

Define
\[
p_i=\sum_j d_{ij},\qquad
P_l=\frac1k\sum_{a,b}\eta^{l(a-b)}e_{ab}.
\]
The \(P_l\)'s are the rank-one orthogonal projections onto the normalized Fourier vectors \(k^{-1/2}(\eta^{la})_{a\in\mathbb Z_k}\) in the matrix summand. Hence the \(2k\) nonzero projections \(p_i,P_l\) are again mutually orthogonal and sum to \(1\), and span a commutative unital *-subalgebra.

The scalar-scalar part of \(\Delta(p_i)\) from (1) is \(\sum_l p_l\otimes p_{i-l}\). For its matrix-matrix part, compute directly
\[
\begin{aligned}
\sum_l P_l\otimes P_{i-l}
&=\frac1{k^2}\sum_{l,a,b,c,d}
 \eta^{l(a-b)+(i-l)(c-d)} e_{ab}\otimes e_{cd}\\
&=\frac1k\sum_{a-b=c-d}\eta^{i(a-b)}e_{ab}\otimes e_{cd}\\
&=\frac1k\sum_{a,b,j}\eta^{i(a-b)}e_{ab}\otimes e_{a+j,b+j}.
\end{aligned}
\]
The second line is the exact roots-of-unity sum and the third is the bijection \(j=c-a=d-b\). This matches the matrix-matrix contribution after summing the first line of (1) over \(j\).

For \(\Delta(P_i)\), multiply the second line of (1) by \(\eta^{i(a-b)}/k\) and sum over \(a,b\). In its first part set \(a'=a-n,b'=b-n\), which keeps \(a-b=a'-b'\), and sum \(d_{-m,-n}\) over \(n\). This yields \(\sum_m p_{-m}\otimes P_{i+m}=\sum_l p_l\otimes P_{i-l}\). Similarly the second part, with coefficient \(\eta^{(i-m)(a-b)}\), yields \(\sum_m P_{i-m}\otimes p_m\). Therefore
\[
\begin{aligned}
\Delta(p_i)&=\sum_l p_l\otimes p_{i-l}+\sum_l P_l\otimes P_{i-l},\\
\Delta(P_i)&=\sum_l p_l\otimes P_{i-l}+\sum_l P_{i-l}\otimes p_l .
\end{aligned}
\tag{3}
\]
Identifying \(p_i=f_{(i,0)}\) and \(P_i=f_{(i,1)}\) now gives exactly the function Hopf *-algebra of the ordinary abelian group \(T_k=\mathbb Z_k\times\mathbb Z_2\) with coordinatewise addition. Again the counit is evaluation at \((0,0)\). Thus \(C(T_k)\subseteq A_k\) is a second actual commutative Hopf *-subalgebra.

## 4. Their magic matrix entries generate the full noncommutative algebra

For any finite ordinary group \(K\), its regular left multiplication action produces the magic corepresentation with entries
\[
W^K_{a,b}=f_{ab^{-1}}\in C(K),\quad a,b\in K.
\tag{4}
\]
For fixed a or b the subscripts \(ab^{-1}\) run through K bijectively; the entries are the mutually orthogonal projections of a partition of unity. Moreover \(\Delta(W^K_{a,b})=\sum_c W^K_{a,c}\otimes W^K_{c,b}\) because \((ac^{-1})(cb^{-1})=ab^{-1}\). Thus (4) is an actual magic unitary corepresentation, and all the point indicators occur in it.

Use (4) inside the two unital Hopf *-subalgebras (2)–(3). Their block diagonal direct sum
\[
W=W^{D_k}\oplus W^{T_k}\in M_{4k}(A_k)
\]
is an actual magic unitary (cross-block entries are zero) with the same coproduct relation, now in \(A_k\otimes A_k\). Its coefficients include every \(q_j,E_a,p_i,P_l\). They generate ALL of \(A_k\), for the following explicit reasons:
\[
p_i q_j=d_{ij},\qquad E_a P_0 E_b=\frac1k e_{ab}.
\tag{5}
\]
The first product projects onto the common scalar index; the second is ordinary matrix-unit multiplication using the uniform Fourier projection \(P_0=(1/k)\sum_{m,n}e_{mn}\). Hence every scalar basis idempotent and every matrix unit is in the generated unital *-algebra. We do NOT assume the two subalgebras commute with each other; indeed their two distinct bases on \(M_k\) produce the noncommutativity.

The universal property of \(S_{4k}^+\) applied to \(W\) consequently gives a SURJECTIVE Hopf *-homomorphism
\[
\boxed{\operatorname{Pol}(S_{4k}^+)\twoheadrightarrow A_k.}
\]
Equivalently the Sekine compact quantum group is a quantum permutation subgroup of \(S_{4k}^+\), acting faithfully on an ordinary finite set of \(4k\) points. This proves the affirmative answer for every \(k\ge2\), in particular all original \(k>3\), simultaneously. If one extends Sekine's formulas to \(k=1\), the algebra is already the commutative two-point group algebra of functions and is trivially a quantum permutation group; (2)–(5) still apply. No computation or finite-parameter verification is required.

The actual graph quantum automorphism realization question and classification/minimal cardinality of all faithful actions are not asserted here. This is the precise finite-set embedding question explicitly singled out at the end of Banica–McCarthy.

Native Lean verification is pending.

## Companion theorem: no nontrivial Sekine quantum group is the full quantum automorphism group of a finite ordinary graph

Released December 9, 2026 as a companion to the affirmative finite-set embedding proof above. This addresses the broader Frucht context of Banica–McCarthy, *The Frucht property in the quantum group setting*, arXiv:2106.04999v3, Glasgow Math. J. 64 (2022), 603–633, closing paragraph p.39. They explicitly leave open even whether Sekine quantum groups are quantum permutation groups for k>3; the companion proves yes, and this stronger result proves no graph realizes them as its full quantum group, for **every k≥2**. This is not just an obstruction for the specific 4k-point representation. We analyze arbitrary finite-set actions with their actual coproduct. The k=1 extension is the ordinary group C2 and has Frucht, so is the expected degenerate exception.

The exact standard Sekine formulas, notation, and prior-art credits are as in the affirmative note (Zhang arXiv:1809.02798 Definition1.2). We also credit Banica–McCarthy themselves for orbital obstruction methods, Banica–Bichon–Natale's commutative coideal criterion, and the standard elementary disjoint-automorphisms construction (Schmidt criterion). Here the new classification uses the scalar-block/matrix-block Haar weight balance, Weyl stabilizer coset projection algebras, and a compatible character on all single cyclic-qudit Weyl contexts (proved from scratch below). It does not assume any noncontextual model for arbitrary quantum measurements, and does not rely on generalized contextuality claims about Clifford transformations or several qudits. Recent Sekine, Frucht and registry exact searches found no all-k ordinary graph classification. Priority provisional. No numerical search was needed; native Lean verification is pending.

## 1. Exact arbitrary magic-action orbit structure

Let \(k\ge2\), \(A=A_k=\mathbb C^{k^2}\oplus M_k(\mathbb C)\) be the Sekine Hopf C*-algebra of the prior note, and suppose \(u=(u_{xy})_{x,y\in V}\) is any magic unitary corepresentation of \(A\) acting faithfully on a finite ordinary vertex set \(V\) (its coefficients generate \(A\)). Suppose it commutes with the adjacency matrix of a finite ordinary graph \(G\) on \(V\). Write \(P_{xy}\) for the matrix-summand component of the actual projection \(u_{xy}\), so the \(P\)'s form a magic matrix over \(M_k(\mathbb C)\).

The entire classical subgroup of the Sekine compact quantum group is the set of its \(k^2\) scalar characters \(\chi_{a,b}\) (evaluation at \(d_{ab}\)); the matrix summand has no characters for k≥2. Their convolution is addition in \(\Gamma=\mathbb Z_k^2\), by the exact coproduct. Thus the ordinary permutations \(\chi_{a,b}(u)\) give an action of this abelian group \(\Gamma\) on \(V\) by graph automorphisms. This action is faithful as a group action since the actual \(u\) generates \(A\); two characters agreeing on all its entries are equal.

The quantum orbits are the equivalence classes of \(u_{xy}\ne0\): reflexivity follows from the counit, symmetry from the antipode, and transitivity because if \(u_{xz},u_{zy}\ne0\), the positive projection \(u_{xz}\otimes u_{zy}\) is one term of \(\Delta(u_{xy})=\sum_w u_{xw}\otimes u_{wy}\), so \(u_{xy}\ne0\). Fix a quantum orbit \(Q\) of cardinality \(N\). The Haar state on \(A_k\) is
\[
h(d_{ab})=\frac1{2k^2},\qquad h(e_{ab})=\frac{\delta_{ab}}{2k}.
\]
For clarity this follows directly from the coproduct: applying \(h\otimes id\) or \(id\otimes h\) to \(\Delta(d_{ij})\) yields respectively its scalar-unit and matrix-unit parts with equal coefficient \(1/(2k^2)\); applying it to \(\Delta(e_{ab})\), the root sum over \(m\) vanishes unless \(a=b\) in the term with \(h(d_{mn})\), while the other term's diagonal trace vanishes unless \(a=b\), giving coefficient \(1/(2k)\) on both summands when equal. It is a normalized positive faithful trace.

For \(x,y\in Q\), \(h(u_{xy})=1/N\). Indeed applying \(id\otimes h\) to the corepresentation identity gives \(\sum_z u_{xz} h(u_{zy})=h(u_{xy})1\). Multiplying by the nonzero row projection \(u_{xw}\) for any \(w\in Q\) shows all \(h(u_{wy})\) equal; the column sum gives \(N\) times this value equal to1.

Partition \(Q\) into its scalar \(\Gamma\)-orbits. If \(x,y\) are in one such orbit \(X\) of size \(s\), then exactly \(k^2/s\) group elements carry \(y\) to \(x\). Thus the scalar-support contribution to \(h(u_{xy})\) is \(1/(2s)\). If in distinct scalar orbits it is zero. Using the matrix-trace contribution gives exactly
\[
\operatorname{rank}(P_{xy})=
\begin{cases}
2k/N-k/s,&x,y\in X,\ |X|=s,\\
2k/N,&x,y\text{ in different }\Gamma\text{-orbits in }Q.
\end{cases}
\tag{1}
\]
Nonnegativity of the first formula implies each scalar orbit has \(s\ge N/2\). Hence there are precisely two possibilities:

* **Unsplit:** \(Q\) is itself one scalar orbit \(X\), size \(s=N\). Every matrix projection for \(x,y\in X\) has rank \(k/s>0\), so \(s\) divides \(k\).
* **Split:** \(Q\) consists of exactly two scalar orbits \(X,Y\) of the same size \(s=N/2\). The matrix projection for two vertices in the same scalar orbit is zero, whereas between the two orbits it has rank \(k/s>0\), so again \(s\mid k\).

There is no other kind of quantum orbit. For each fixed column \(y\), all nonzero matrix projections \(P_{xy}\) are exactly those \(x\) in a single scalar orbit of size \(s\), and form a partition of the matrix identity into \(s\) nonzero orthogonal projections; the same assertion holds for rows (possibly the opposite scalar orbit in the split case). This argument handles trivial one-point orbits as well.

## 2. Each scalar orbit gives an isotropic Weyl subgroup

Let \(Z e_j=\eta^j e_j,\ Xe_j=e_{j+1}\) on the standard basis of \(\mathbb C^k\), so \(ZX=\eta XZ\), \(Z^k=X^k=I\). To avoid ambiguity with graph orbits, use \(W_{r,s}=Z^r X^s\) for the Weyl operators, indexed by \(v=(r,s)\in R=\mathbb Z_k^2\). They form an orthogonal basis of \(M_k\) for the trace inner product, with \(\operatorname{Tr}(W_v)=0\) for \(v\ne0\). The product and commutation relations are
\[
W_{r,s} W_{r',s'}=\eta^{-s r'}W_{r+r',s+s'},\qquad
W_vW_w=W_wW_v\iff rs'-sr'=0\pmod k.
\tag{2}
\]
These follow directly from \(ZX=\eta XZ\); trace zero when shift is nonzero, and geometric summation when shift is zero but clock power nonzero.

For a scalar character \(g=(a,b)\), the left slice of the Sekine coproduct on the matrix block, using Zhang's exact (1.2), is
\[
(\chi_{a,b}\otimes id)\Delta(e_{ij})=\eta^{-a(i-j)} e_{i+b,j+b}
=\operatorname{Ad}(Z^{-a}X^b)(e_{ij}).
\tag{3}
\]
Scalar block basis vectors stay in the scalar block under this slice, since their matrix-matrix coproduct term is killed by the scalar character. Hence on an arbitrary coefficient, its matrix component transforms by exactly (3). The corepresentation equation and classical permutation action show
\[
\operatorname{Ad}(Z^{-a}X^b)(P_{xy})=P_{g^{-1}\cdot x,y}.
\tag{4}
\]
Conjugation in (3) acts on \(W_{r,s}\) by the scalar \(\eta^{-a s-b r}\). This is a perfect pairing between \(\Gamma\) and \(R\); each \(v\) specifies the ordinary character \(\chi_v(g)=\eta^{-a s-b r}\) of \(\Gamma\).

For a classical orbit \(O\) of size \(s\), its point stabilizer \(H_O\le\Gamma\) is the same for every point, since \(\Gamma\) abelian. Define the annihilator \(K_O=H_O^\perp\le R\) under that perfect pairing, of size \(s\). The fixed space in \(M_k\) of all conjugations (3) with \(g\in H_O\) is exactly
\[
B_O=\operatorname{span}_{\mathbb C}\{W_v:v\in K_O\},
\tag{5}
\]
by the independent Weyl basis and the pairing. This is also a unital *-subalgebra since \(K_O\) is a subgroup and Weyl multiplication remains within it.

Equation (4) makes \(P_{xy}\in B_O\) whenever \(x\in O\), including zero entries. Choose a column \(y\) in the same quantum orbit for which the nonzero matrix entries are exactly its \(s\) rows \(x\in O\); this exists by §1 in either case. These \(s\) projections are pairwise orthogonal and nonzero, so linearly independent; since \(\dim B_O=|K_O|=s\), they span \(B_O\). Thus \(B_O\) is **commutative**, implying by (2) that \(K_O\) is isotropic (determinants zero modulo \(k\) for every pair in it). These same \(s\) projections are its minimal spectral projections, because they span the s-dimensional commutative algebra and sum to its unit.

Every row \(x\in O\) also has exactly \(s\) nonzero matrix projections by §1, all in \(B_O\) by (4), orthogonal and summing to identity; hence they too run through exactly all of its minimal spectral projections. Every column has its nonzero entries in a single classical orbit \(O\), similarly enumerating the minimal projections of \(B_O\). In particular **every** nonzero matrix coefficient of **every** faithful magic action has this precise stabilizer-context form. No classification of arbitrary projections or arbitrary commuting Weyl observables has been assumed.

## 3. A compatible character on every single-qudit commuting Weyl context

We prove an elementary lemma for every modulus \(k\). There exists a choice of complex number \(\nu(W_v)\) of modulus1 for each Weyl basis element, with \(\nu(I)=1\), extended to scalar multiples by \(\nu(\lambda W_v)=\lambda\nu(W_v)\), such that
\[
\nu(W_vW_w)=\nu(W_v)\nu(W_w)
\quad\text{whenever }W_vW_w=W_wW_v.
\tag{6}
\]
Consequently its linear extension on \(B_K=\operatorname{span}\{W_v:v\in K\}\) for any isotropic subgroup \(K\) is a unital *-character (relations (2) and (6) imply multiplicativity termwise, and \(\nu(W_v^*)=\overline{\nu(W_v)}\) since \(W_v^*\) commutes with \(W_v\)). This is only a compatible assignment on the commuting Weyl contexts of one cyclic qudit. It is not a positive state on the whole matrix algebra or a claim about all stabilizer processes.

**Prime-power induction.** First take \(k=p^a\) for a prime \(p\). Dimension \(1\) is trivial. Let \(R=(\mathbb Z_{p^a})^2\), and call a vector primitive if at least one coordinate is a unit modulo \(p^a\), equivalently not in \(pR\).

For a=1, \(pR=\{0\}\) already has the compatible assignment. For \(a\ge2\), write \(m=p^{a-2}\) and assume the lemma for modulus \(m\), including m=1. The algebra spanned by \(\{W_{pr,ps}:r,s\in\mathbb Z_{p^{a-1}}\}\) has a unital *-homomorphism onto the Weyl algebra in dimension \(m\) given by
\[
W_{pr,ps}\longmapsto Z_m^r X_m^s.
\tag{7}
\]
Indeed the displayed source vectors are a linearly independent basis of that subalgebra, and \(m\mid p^{a-1}\) makes the definition unambiguous in the target. The product phase in (2) becomes \(\eta^{-p^2 s r'}=\exp(-2\pi i s r'/m)\), precisely the target phase. Thus the basis-defined linear map preserves products and unit, and it respects adjoints by the same relation (or because the basis consists of unitaries and it preserves inverse); it is surjective as the two basic target Weyls appear. If two source basis elements in \(pR\) commute, so do their images. Compose the inductive assignment with (7); it gives the required compatible values on ALL of \(pR\), including degenerate image scalars. The case a=2 maps to the one-dimensional target and is included.

Now for each primitive vector \(v\in R\), every vector commuting with it is a multiple of \(v\). If \(r\) is invertible, for example, \(rs'-sr'=0\) gives \(s'=s r^{-1}r'\); the other coordinate case is identical. Thus the isotropic subgroup \(C=\langle v\rangle\) is exactly its maximal commuting subgroup. It is cyclic of order \(p^a\). Distinct such primitive cyclic subgroups meet only inside \(pR\), because any common primitive vector generates both. Moreover \(C\cap pR=pC\).

On \(B_{pC}\subset B_C\), the already chosen values define a unital character by multiplicativity on this commuting subgroup. It extends to a unital *-character on the finite-dimensional commutative algebra \(B_C\): decompose the nonzero selected minimal projection of \(B_{pC}\) into minimal projections of the larger \(B_C\), and select any one of those. Define \(\nu\) on \(C\) using this character. For different primitive cyclic subgroups these new definitions agree on their intersection, since all agree with the predetermined \(pR\)-values. All remaining vectors are exactly \(pR\). Any commuting pair either lies entirely within \(pR\) or has a primitive vector, in which case both lie in its cyclic \(C\). Thus (6) holds everywhere. This closes the induction for *every* prime power, including all powers of two, without dividing by2.

**General modulus.** Factor \(k=\prod_i k_i\) into relatively prime prime powers. Under the Chinese remainder basis identification \(e_x\mapsto\bigotimes_i e_{x_i}\), the shift is \(\bigotimes_i X_{k_i}\). The clock is \(\bigotimes_i Z_{k_i}^{c_i}\), where \(c_i\) is the inverse of \(k/k_i\) modulo \(k_i\): indeed \(x=\sum_i (k/k_i)c_i x_i\pmod k\). Thus the actual \(W_{r,s}\) maps to \(\bigotimes_i W^{(i)}_{c_i r_i,s_i}\). If two Weyls commute modulo k, their determinant is zero modulo each \(k_i\), and after multiplying the first coordinate by \(c_i\) their local factors commute as well. Define \(\nu(W_{r,s})\) to be the product of the local assignments. The tensor product equality verifies (6), including the exact scalar phases, since both sides multiply the same local values. This establishes the lemma in every modulus.

**Pairwise nonorthogonality of the selected projections.** For any isotropic \(K\), let \(e_K\) be the unique minimal projection of the commutative algebra \(B_K\) on which the chosen character is1. Explicitly,
\[
e_K=\frac1{|K|}\sum_{v\in K}\overline{\nu(W_v)}\,W_v.
\tag{8}
\]
Indeed the rephased \(T_v=\overline{\nu(W_v)}W_v\) form a genuine unitary representation of \(K\) by (2),(6), so averaging gives a projection, with nonzero trace \(k/|K|\), and common eigenvalue \(\nu(W_v)\) for each original \(W_v\). All other characters annihilate it by the group character sum; equivalently the selected joint eigenspace projection is minimal in \(B_K\). For two isotropic groups K,L, expansion and trace orthogonality of Weyls imply
\[
\operatorname{Tr}(e_K e_L)
=\frac{k\,|K\cap L|}{|K|\,|L|}>0.
\tag{9}
\]
Precisely the terms with indices \(v,w=-v\) survive; they are in \(K\cap L\), and \(T_v T_{-v}=I\) by the consistent assignment. There is always the \(v=0\) term. Thus no two selected projections are orthogonal, despite possibly noncommuting algebras. This is exactly the property needed below, not a state on \(M_k\).

## 4. Split case: a genuinely extra classical automorphism

For each \(x,y\in V\), set \(s_{xy}=1\) if \(P_{xy}\ne0\) and \(P_{xy}\) is the projection \(e_{K_O}\) selected in §3, where \(x\in O\); otherwise set \(s_{xy}=0\). By §2 each row enumerates exactly the minimal projections of its \(B_O\) on nonzero columns, and each column has its nonzero rows in a single orbital \(O\) and enumerates exactly that \(B_O\). Thus \(s\) is an ordinary permutation matrix. Write its permutation as \(\sigma\).

For incompatible ordered vertex pairs, namely \(A_G(x,y)\ne A_G(a,b)\), the magic adjacency equation implies \(u_{ax}u_{by}=0\): multiply the relevant entry of \(uA_G=A_Gu\) by those two magic projections on left and right and use row/column orthogonality. Hence their matrix components also multiply to zero. If \(a=\sigma(x)\), \(b=\sigma(y)\), both matrix components are selected minimal projections from §3; (9) says their product cannot be zero. Therefore \(A_G(\sigma(x),\sigma(y))=A_G(x,y)\) for every pair, so \(\sigma\) is an actual ordinary graph automorphism.

If even one quantum orbit is split, its same-side matrix coefficients vanish and all its cross-side coefficients are precisely those eligible for the permutation \(s\). Thus \(\sigma\) exchanges its two different scalar \(\Gamma\)-orbits. Every scalar character permutation preserves both scalar orbits individually: this is the definition of those orbits. Hence \(\sigma\) is **not** one of the permutations coming from the classical subgroup \(\Gamma\) of \(A\).

In particular, if \(A\) were the full quantum automorphism algebra of G with its faithful fundamental magic matrix (transported under a Hopf *-isomorphism), every ordinary automorphism of G would correspond to one of its actual scalar characters. The extra \(\sigma\) contradicts this. This handles any split orbit, irrespective of all other orbit types.

## 5. Unsplit case: the graph necessarily has infinite quantum automorphism group

Suppose now every quantum orbit is unsplit. Thus all graph vertices are partitioned into classical orbits \(O\) with stabilizer \(H_O\), and the full quantum matrix block on each such orbit has coefficients in \(B_O\). Faithfulness of the magic action implies that the \(K_O\)'s generate the entire group \(R=\mathbb Z_k^2\). Indeed the matrix component of the generated algebra is all \(M_k\); if \(L\) is the proper subgroup generated by the \(K_O\)'s, every matrix coefficient would lie in the *-subalgebra \(\operatorname{span}\{W_v:v\in L\}\) by (2),(5), of dimension \(|L|<k^2\), impossible.

Choose any prime factor \(p\) of \(k\), with \(p^a\) its full power in \(k\), so the corresponding Chinese remainder component of \(R\) is \(R_p=(\mathbb Z_{p^a})^2\). Every subgroup \(K_O\) of the finite abelian group \(R\) is exactly the product of its primary subgroups (use integer CRT idempotents on each element); denote its p-component by \(K_{O,p}\). Isotropy implies each \(K_{O,p}\) isotropic modulo \(p^a\). As in §3, if it contains a primitive vector, then all its elements are multiples of that vector, so \(K_{O,p}\) is exactly a primitive cyclic subgroup C of order \(p^a\). Otherwise it is contained in \(pR_p\).

There must be at least **two distinct** primitive cyclic subgroups \(C_1,C_2\) among the \(K_{O,p}\)'s. Otherwise all their images modulo p span at most a single line, contradicting that the global \(K_O\)'s generate R, hence that their p-components generate \(R_p\). (In fact two linearly independent directions modulo p occur, though mere distinctness suffices.)

For each such C choose a nontrivial character \(\xi_C:C\to\mathbb T\) of order p, trivial on \(pC\) (the cyclic group \(C/pC\) has order p). Define a translation on each classical orbit O as follows. Under the perfect pairing, each translation element of \(\Gamma/H_O\) corresponds to a character of \(K_O\), by evaluation of \(\chi_v\) on a representative \(g\in\Gamma\). If \(K_{O,p}=C\), choose the translation whose character equals \(\xi_C\) on that primary component, trivial on all other primary components. If \(K_{O,p}\ne C\), choose the identity translation. These translations exist because the map \(\Gamma/H_O\to\widehat{K_O}\) is an isomorphism by duality of finite abelian groups. On an orbit, any such translation is an actual permutation; their product over disjoint orbits defines a permutation \(\tau_C\) of V.

We verify \(\tau_C\) is an ordinary automorphism of the actual graph, without presupposing its global translation is in \(\Gamma\). If two orbits O,O' are both selected, their character assignments agree on the intersection \(K_O\cap K_{O'}\), since they have the same p-component and \(\xi_C\), all other components trivial. If neither is selected, both trivial. If exactly O is selected and O' is not, their p-component intersection is contained in \(pC\): either \(K_{O',p}\subseteq pR_p\), or it is a different primitive cyclic subgroup, which cannot share a primitive vector with C. Hence again the restrictions agree, as \(\xi_C\) is trivial on \(pC\). Thus for every pair of orbits their character assignments agree on \(K_O\cap K_{O'}\).

This pairwise condition means each pair of translations is realized simultaneously by one actual element \(g\in\Gamma\) (which may depend on the pair of orbits). To check it, take representatives \(g_O,g_{O'}\). Agreement on \(K_O\cap K_{O'}=(H_O+H_{O'})^\perp\) means their difference lies in its annihilator \(H_O+H_{O'}\). This is precisely the condition for the two cosets \(g_O+H_O\) and \(g_{O'}+H_{O'}\) to have a common element g. For any ordered vertices \(x\in O,y\in O'\), this g acts as \(\tau_C\) on both. Since g is a scalar character permutation, it preserves graph adjacency. Hence \(\tau_C\) also preserves adjacency for every ordered pair, and is an automorphism.

Translation on a transitive orbit of an abelian group is regular modulo its stabilizer. Thus every nonidentity translation moves every vertex of that orbit. Our nontrivial \(\tau_C\) has order p and support exactly the union of those O with \(K_{O,p}=C\). In particular the automorphisms \(\tau_{C_1},\tau_{C_2}\) just constructed are nontrivial and have disjoint support.

For completeness, two such disjoint ordinary automorphisms of order p force the full graph quantum automorphism algebra to have an infinite-dimensional quotient. On the support \(S_i\) of \(\tau_{C_i}\), let its cyclic group act by the classical magic matrix with coefficients in \(C(\mathbb Z_p)\) from its permutation action. Extend the two matrices block diagonally to V, using two independent unital factors \(C(\mathbb Z_p)*C(\mathbb Z_p)\) and the identity on the remaining vertices. This is an actual magic matrix. It commutes with the adjacency on each support separately because the cyclic action is by automorphisms. The cross adjacency between the two supports is constant along each movement orbit of the first group when the second vertex is fixed, and constant along each movement orbit of the second group when the first vertex is fixed: this follows because each individual automorphism fixes everything outside its own support. Thus multiplication by either magic block leaves the cross adjacency unchanged, on the appropriate side; all cross adjacency to the remaining fixed vertices satisfies the same property. Hence the full block magic commutes with the actual adjacency even though the two coefficient factors need not commute. Each support has an orbit of length p, so the magic coefficients there include all p point indicators of its cyclic group and generate that factor. The resulting graph quantum automorphism algebra surjects onto the full free product. Fourier transform identifies \(C(\mathbb Z_p)\cong C^*(\mathbb Z_p)\), and the full free product is \(C^*(\mathbb Z_p*\mathbb Z_p)\). The discrete free product has infinitely many distinct reduced words, so its full group C*-algebra is infinite-dimensional (the regular representation already has linearly independent group elements). This is the direct disjoint-automorphisms witness of infinite quantum symmetry.

Thus in the unsplit case \(Qut(G)\) is necessarily infinite-dimensional, and cannot equal finite-dimensional \(A_k\).

## 6. Exact full conclusion

Any graph with an actual faithful magic action of the Sekine quantum group has either a split quantum orbit, yielding a classical automorphism outside its existing classical subgroup, or no split orbit, forcing the entire graph quantum automorphism group infinite-dimensional. Neither case permits \(A_k\) itself to be the full automorphism algebra. We obtain for every \(k\ge2\):
\[
\boxed{\text{The Sekine quantum group embeds in }S_{4k}^+
\text{ but is not }Qut(G)\text{ for any finite ordinary graph }G.}
\]
The affirmative assertion is the separate explicit 4k proof already independently audited. The negative assertion above handles all possible ordinary finite-set actions, not just that one. The \(k=1\) ordinary group \(C_2\) exception has the usual Frucht property. No assertion is made about ordinary graph realization for arbitrary other families of finite quantum groups, arbitrary measurement contextuality, or quantum graphs with noncommutative vertex algebras.

Two independent internal adversarial audits passed. Native Lean verification is pending.
