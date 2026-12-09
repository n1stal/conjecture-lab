# Complete classification of complementary orthogonal two-piece decompositions of a pair of projections

**Jaime Nistal · Conjecture Lab · AI-assisted research with OpenAI Codex**  
**Released 9 December 2026.** Mathematical proof independently audited twice; novelty is provisional, not externally peer reviewed. Native Lean verification is pending.
## Weber, Quantum Permutation Matrices (2023), Problem 3.5

Primary M. Weber, *Quantum Permutation Matrices*, Complex Analysis and Operator Theory 17, 37 (2023), DOI https://doi.org/10.1007/s11785-023-01335-x, published https://link.springer.com/article/10.1007/s11785-023-01335-x §3.2 lines354–358. The precise problem is to classify all decompositions of two orthogonal projections p,q in B(H) as p=p1+p2, q=q1+q2 with p1 orthogonal to q1 and p2 orthogonal to q2. There are no rank or nonzeroness restrictions in the statement. We give a complete parameterization on arbitrary complex Hilbert spaces, including infinite and nonseparable, with no closed-range assumption. This classifies every actual solution, not just unitary equivalence classes or existence. It extends verbatim to arbitrary von Neumann algebras. The nearby same-space 2×4 completion question, Problem3.4, is distinct and not claimed here.

The ingredients are standard elementary projection algebra and the polar decomposition, closely related to Halmos, *Two subspaces*, Trans. AMS 144 (1969), 381–389, which Weber explicitly suggests at line358. We credit Halmos; the following is a direct application useful for the literal decomposition question, not a new general two-projections structure theorem. Expanded exact problem/title/author searches, projection decomposition/polar classification, indexed Conjectures.io, Palomar, TrureTuring, EvidencePress, LTS, Hexagon searches did not find an exact prior published parameterization of Weber P3.5; given the elementary nature of this argument, novelty is especially provisional, not an assertion that the method is new.

### 1. Complete classification

Put U=pH, V=qH, and let B:V→U be Bv=pv. Thus its adjoint B*:U→V is restriction of q. Let B=W C be its polar decomposition, with C=(B*B)^{1/2} on V. Decompose
\[
V=V_+\oplus V_0,\qquad V_0=\ker B,\quad V_+=(\ker B)^\perp,
\]
\[
U=U_+\oplus U_0,\qquad U_0=\ker B^*,\quad U_+=(\ker B^*)^\perp .
\]
The partial isometry W restricts to a unitary V_+→U_+ and vanishes on V_0. Equivalently V_+=\overline{\mathrm{ran}\,C}, U_+=\overline{\mathrm{ran}\,B}. We do not invert C, which need not have bounded inverse or closed range.

Choose independently:
* Any orthogonal projection e on V_+ commuting with C|V_+.
* Any orthogonal projection f on V_0.
* Any orthogonal projection g on U_0.

Define q1 to act on V by e⊕f and zero on V^\perp; q2 is q−q1. Define p1 to act on U by
\[
W(I_{V_+}-e)W^*\ \oplus\ g
\]
and zero on U^\perp, and p2=p−p1. This is a bijection between the independent parameter triples (e,f,g) and all labeled solutions. In particular q1's freely chosen spectral reducing part is complemented, transported by W, to p1's corresponding part. Kernel parts are completely free.

### 2. Necessity and sufficiency

Suppose a solution is given. Since a sum of orthogonal projections is itself a projection only when the summands are orthogonal, p1 and p2 are orthogonal and subordinate to p; likewise q1,q2 subordinate to q. For two terms, this standard fact follows directly from p1+p2=p: p1≤p as positive operators; then for x∈ker p, 0≤⟨p1x,x⟩≤⟨px,x⟩=0, so p1x=0, hence p1≤p in the range sense, and p2=p−p1.

Let S=2(p1|U)−I_U and T=2(q1|V)−I_V. They are selfadjoint involutions, and
\[
p_1 q_1=0\ \Longleftrightarrow\ (I_U+S)B(I_V+T)=0,\qquad
p_2 q_2=0\ \Longleftrightarrow\ (I_U-S)B(I_V-T)=0.
\]
For instance q1H⊂V and the restriction of p1 to any vector in V is p1|U followed after B, since p1=p1p. These two vanishings together are equivalent to the single linear intertwining equation
\[
SB=-BT. \tag{1}
\]
Indeed subtract the two expanded equalities to obtain 2(SB+BT)=0. Conversely (1) gives SBT=−B because T²=I, so both expansions vanish.

Taking adjoints gives B*S=−TB*, whence
\[
SBB^*=BB^*S,\qquad TB^*B=B^*BT.
\]
Therefore S leaves U_0 and U_+ invariant, T leaves V_0 and V_+ invariant; T commutes with C by positive square-root functional calculus. On V_+ substitute B=WC into (1):
\[
S W C=-W C T=-W T C.
\]
The range of C is dense in V_+, so the bounded operators agree there, giving
\[
S|U_+=-W(T|V_+)W^*.
\]
There is no restriction on S|U_0 or T|V_0 because B annihilates V_0 and its range lies in U_+. Let e=(I+T|V_+)/2, f=(I+T|V_0)/2, g=(I+S|U_0)/2. They are exactly the three chosen projections in §1, and recover p1,q1 by the displayed formulas; hence all solutions are obtained uniquely.

Conversely start with arbitrary (e,f,g) as in §1. The resulting S,T are selfadjoint signs, T commutes with C, and S W=−W T on V_+. On V_0, B=0 and T preserves V_0. Thus (1) holds on all V. The expanded equivalence proves the required orthogonal cross-pairs; complementary splits by construction sum to p,q. This proves the entire literal classification, including zero projections, coincident ranges, wholly orthogonal ranges, and generic-position continuous spectra.

### 3. Finite-dimensional explicit ranks and topology

If the two ranges are finite dimensional, write r=rank B, α=dim U−r, β=dim V−r. Let σ_1,…,σ_k be the distinct positive eigenvalues of C, with multiplicities m_j summing to r. Commutation with C is precisely preserving each eigenspace, so e is a direct sum of arbitrary projections on the C-eigenspaces, of ranks t_j∈{0,…,m_j}. Let t=Σ t_j, a=rank g∈{0,…,α}, b=rank f∈{0,…,β}. Then
\[
\operatorname{rank}p_1=r-t+a,\qquad \operatorname{rank}q_1=t+b.
\]
Every integer t∈[0,r] can be realized by filling rank capacities m_j. Thus prescribed integer ranks x=rank p1, y=rank q1 are feasible exactly when
\[
0\le x\le r+\alpha,\quad 0\le y\le r+\beta,\quad
r\le x+y\le r+\alpha+\beta.
\]
Necessity immediate above. Sufficiency follows since the interval of permissible t is
\[
[\max(0,y-\beta,r-x),\ \min(r,y,r-x+\alpha)],
\]
and every lower endpoint is ≤ every upper endpoint by the displayed inequalities; all endpoints integers. Choose t there, distribute it among eigenspaces, and set a=x-r+t, b=y-t.

The full parameter space in the operator norm topology (equivalently any matrix norm) is the finite disjoint union over all rank choices (t_j,a,b) of
\[
\prod_j \mathrm{Gr}_{\mathbb C}(t_j,m_j)\ \times\
\mathrm{Gr}_{\mathbb C}(a,\alpha)\ \times\
\mathrm{Gr}_{\mathbb C}(b,\beta).
\]
Indeed projections of fixed rank correspond homeomorphically to complex Grassmannians, the explicit parameter map and its inverse are continuous block compressions and conjugations, and distinct rank choices are in different components since rank is locally constant for projections. Each product is connected, hence these are exactly the components. In infinite dimensions §1 itself is the exact commutant parameterization and does not presume discrete spectrum.

### 4. Von Neumann algebra extension

For p,q projections in an arbitrary von Neumann algebra M, the same classification may be formulated intrinsically. Use the polar decomposition of pq in M, with initial support v=s(qpq)≤q, final u=s(pqp)≤p, and partial isometry w with w*w=v, ww*=u. Choose e∈vMv a projection commuting with (qpq)^{1/2}, f∈(q−v)M(q−v) a projection, and g∈(p−u)M(p−u) a projection. Then
\[
q_1=e+f,\quad q_2=q-q_1,\qquad p_1=w(v-e)w^*+g,\quad p_2=p-p_1
\]
give all internal solutions in M, uniquely. A faithful normal Hilbert representation reduces the proof to §§1–2 (support and polar decomposition remain in M), and every parameter can be recovered by corner compression in M. This extension requires no trace, type, separability, or finite-dimensionality condition. It does not falsely assume polar support projections belong to an arbitrary non-von-Neumann C*-algebra.

