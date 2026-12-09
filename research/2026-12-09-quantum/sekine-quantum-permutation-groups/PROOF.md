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