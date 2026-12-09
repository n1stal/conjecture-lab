# The concrete Jung–Weber triple-product model of S₄⁺ is faithful

**Jaime Nistal · Conjecture Lab · AI-assisted research with OpenAI Codex**  
**Released 9 December 2026.** Mathematical proof independently audited twice; novelty is provisional, not externally peer reviewed. Native Lean verification is pending.

Full affirmative proof of Weber's Problem 3.2 and the complete Faroß–Weber faithfulness conjecture, stronger than their computational degree-50 result. Exact matrix proof, no numerical search or approximation.

## 1. Original question, exact model and priority

S. Jung and M. Weber, *Models of quantum permutations*, J. Funct. Anal. 279 (2020), 108516, introduce concrete successive models from an initial 4-point magic unitary R. M. Weber, *Quantum Permutation Matrices*, Complex Anal. Operator Theory 17 (2023), DOI https://doi.org/10.1007/s11785-023-01335-x, Problem3.2 (Springer HTML lines330–337) asks if Example2.9 is a faithful model of size4, even just for all polynomial relations. N. Faroß and M. Weber, *A Concrete Model for the Quantum Permutation Group on 4 Points*, Experimental Mathematics 34 (2025), 162–175, published online Apr13 2024, DOI https://doi.org/10.1080/10586458.2024.2337232, arXiv:2304.09124v1 https://arxiv.org/pdf/2304.09124, Definition2.4, Question2.5, Theorem3.3, §6.1 and Cor6.1 explicitly ask if M=R⊥R⊥R is faithful; they proved the no-separating-polynomial claim through degree50 using Gröbner bases and exact computational rank, but state the all-degree conjecture and stronger C*-faithfulness as open. In the preprint PDF pp4–5:
\[
 R=\begin{pmatrix}
 p&0&1-p&0\\
 1-p&0&p&0\\
 0&q&0&1-q\\
 0&1-q&0&q
 \end{pmatrix},\qquad
 A=C^*(p,q\mid p=p^*=p^2, q=q^*=q^2).
\]
The product ⊥ of magic matrices over different tensor factors is (R⊥S)_{ij}=Σ_k R_{ik}⊗S_{kj}. M=R⊥R⊥R over A⊗A⊗A is precisely their 16-entry concrete matrix, with independent universal p,q in each factor. We prove the universal *-homomorphism Φ:C(S₄⁺)→A⊗A⊗A, u_{ij}↦M_{ij}, is injective on the full C*-algebra. This settles Problem3.2 and the stronger publication conjecture. In particular, no noncommutative polynomial of any degree vanishes on M without vanishing on universal u, and no successive separation at n≥3 remains.

Expanded exact searches for title, both authors (Faroß/Faross), Problem3.2, Question2.5, R⊥3 and Euler/Pauli faithfulness, indexed registries Conjectures.io, Palomar, TrureTuring, LTS, Hexagon, and 2026 arXiv found no exact prior proof. LAIF arXiv:2612.01141v1 full HTML has no “Faroß” or “quantum permutation” match. Dec2 2026 AI-assisted Banica *The modeling conjecture for quantum permutation groups* (Hexagon 2612.00200v1) cites Faroß–Weber but addresses inner faithfulness of universal flat models for sizes6–9 (and finite flat samples), not the present C*-faithfulness of this specific triple R. The older faithful Pauli model itself (Banica–Collins 2008) is important prior art and is used explicitly, not claimed new. Priority remains provisional.

## 2. Fourier transform of the exact concrete matrix

Use 0,1,2,3 indices temporarily. Let
\[
 H=\frac12\begin{pmatrix}
 1&1&1&1\\
 1&1&-1&-1\\
 1&-1&1&-1\\
 1&-1&-1&1
 \end{pmatrix}.
\]
H=H^T=H^{-1}. Its first column is the normalized constant vector, the other three are the nontrivial characters of the Klein four group in the displayed order. Put S=2p−1, T=2q−1, A_0=(S+T)/2, B_0=(S−T)/2. They are selfadjoint and A_0B_0+B_0A_0=0, A_0²+B_0²=1, by S²=T²=1. Direct row-column multiplication with the actual R gives
\[
 HRH=1\oplus W,\qquad
 W=\begin{pmatrix}0&1&0\\ A_0&0&B_0\\ B_0&0&A_0\end{pmatrix}.
\]
Indeed R sends (1,−1,1,−1) to (1,1,−1,−1), sends (1,1,−1,−1) to (S,−S,T,−T), and sends (1,−1,−1,1) to (S,−S,−T,T). Thus HMH=1⊕(W_1 W_2 W_3), the ordinary product of 3×3 matrices with operator entries embedded in their separate tensor factors; scalar H can pass through tensor products and cancels between the factors.

Let X,Y,Z be the usual Hermitian Pauli matrices, with X²=Y²=Z²=I and XY=iZ,YZ=iX,ZX=iY. For each r=1,2,3, choose arbitrary reals a_r,b_r with a_r²+b_r²=1. Define a genuine representation of the r-th universal A on C² by sending
\[
 p\mapsto(I+a_r Z+b_r X)/2,\qquad
 q\mapsto(I+a_r Z-b_r X)/2 .
\]
These are projections since a_rZ±b_rX selfadjoint and square to identity. Accordingly A_0 maps to a_rZ, B_0 to b_rX. Taking the tensor product yields a true *-representation of A⊗A⊗A on (C²)^{⊗3}; it is valid for the usual minimal tensor product (indeed also the maximal one).

## 3. A fixed four-dimensional reducing subspace

In the table below a three-letter word, e.g. ZIX, denotes Z⊗I⊗X. Let C=YZY, a selfadjoint involution with trace zero. Its +1 eigenspace K has dimension4. We will show it reduces every entry of W_1W_2W_3, and identify the restrictions exactly.

The nine entries, in 1-based 3×3 coordinates, are as follows. The paths come simply from the zero pattern of W above.
\[
\begin{array}{c|l}
 ij & (W_1W_2W_3)_{ij}\hline
11& b_2b_3 IXX\\
12& a_2 IZI\\
13& b_2a_3 IXZ\\
21& a_1a_3 ZIZ+b_1a_2b_3 XZX\\
22& b_1b_2 XXI\\
23& a_1b_3 ZIX+b_1a_2a_3 XZZ\\
31& b_1a_3 XIZ+a_1a_2b_3 ZZX\\
32& a_1b_2 ZXI\\
33& b_1b_3 XIX+a_1a_2a_3 ZZZ
\end{array}
\]
Every displayed Pauli word commutes with C: direct count of positions occupied by different nonidentity Pauli matrices is even. The four two-term pairs satisfy
\[
 XZX=-(ZIZ)C,\quad XZZ=(ZIX)C,\quad
 ZZX=(XIZ)C,\quad ZZZ=-(XIX)C.
\]
These exact equalities use only XY=iZ, YZ=iX, ZX=iY and reverse signs (e.g. (ZIZ)C=(-i)^2XZX=-XZX). On K their C factors become 1.

Put
\[
 Q=\begin{pmatrix}
 IXX&IZI&-IXZ\\
 ZIZ&XXI&ZIX\\
 XIZ&-ZXI&XIX
 \end{pmatrix}\bigg|_K .
\]
Define an actual scalar real rotation matrix for every (a,b) on the unit circle,
\[
 D(a,b)=\begin{pmatrix}0&1&0\\ a&0&b\\ b&0&-a\end{pmatrix}\in SO(3).
\]
Its columns are orthonormal and determinant a²+b²=1. Let g=D(a_1,b_1)D(a_2,b_2)D(a_3,b_3). Expanding the scalar product gives
\[
 g=\begin{pmatrix}
 b_2b_3&a_2&-b_2a_3\\
 a_1a_3-b_1a_2b_3&b_1b_2&a_1b_3+b_1a_2a_3\\
 b_1a_3+a_1a_2b_3&-a_1b_2&b_1b_3-a_1a_2a_3
 \end{pmatrix}.
\]
Comparison with the previous operator table gives the entrywise restriction
\[
 (W_1W_2W_3)_{ij}|_K=g_{ij}Q_{ij}.                       (1)
\]
In particular no chosen generic parameters or nonzero-entry assumption is needed. All signs and identities are exact.

## 4. Identify the fixed Pauli words as the left-right Pauli representation

On K, define
\[
 (L_1,L_2,L_3)=(IZY,XXY,-ZXY)|_K,\qquad
 (R_1,R_2,R_3)=(YXX,IIY,IYX)|_K.
\]
These words commute with C, are selfadjoint involutions, and every L_i commutes every R_j (check tensor positions). Their cyclic multiplication signs on K are
\[
 L_i L_{i+1}=i L_{i+2},\qquad
 R_i R_{i+1}=-i R_{i+2}
 \quad(i\text{ modulo }3).
\]
For example L_1L_2=iXYI=iL_3C and R_1R_2=iYXZ=−iR_3C before restriction. The other two cyclic identities follow by the same Pauli multiplication; this gives the positive and negative chirality Pauli algebras. Direct multiplication also gives
\[
 Q_{ij}=L_i R_j \quad(1\le i,j\le3) .
\]
For audit, a product-table way to check this before restriction: the words L_iR_j equal Q_{ij} times C on (1,1), (2,3), (3,3), and equal Q_{ij} on all remaining entries, as can be checked mechanically from the explicit words. The independent exact Pauli-word verifier below checks all nine without assuming any commuting of same-side Pauli matrices.

The Hermitian Pauli matrices τ_1=X,τ_2=Y,τ_3=Z satisfy the positive chirality relations. On the four-dimensional Hilbert space M₂(C) with normalized Hilbert-Schmidt inner product, their left multiplications \mathcal L_i(T)=τ_i T satisfy positive chirality, while right multiplications \mathcal R_j(T)=Tτ_j satisfy negative chirality because right multiplication reverses the order of products. The two families commute. Each triple, together with identity, represents M₂(C): the explicit relations supply a unital *-homomorphism from M₂(C), which is injective because M₂(C) is simple. Two commuting representations give a unital *-representation of M₂(C)⊗M₂(C)≈M₄(C). On K (dimension4) it is a unital nonzero representation of M₄(C) in B(K)≈M₄(C), hence a *-isomorphism (injective by simplicity, onto by dimensions). The same holds for the left/right representation on M₂(C). Since any *-isomorphism of M₄(C) is implemented by a unitary, there is one FIXED unitary J:K→M₂(C) sending every L_i,R_j to the corresponding \mathcal L_i,\mathcal R_j. Consequently (1) is unitarily equivalent to the 3×3 matrix with entries g_{ij}\mathcal L_i\mathcal R_j.

## 5. Every classical rotation g occurs, not merely an open set

Write S=D(1,0), an order-two proper rotation interchanging e₁ and e₂ and negating e₃. Write X_θ for the ordinary rotation around e₁ with matrix lower 2×2 block [[cosθ,−sinθ],[sinθ,cosθ]]. Then
\[
 D(\cosθ,\sinθ)=X_θ S,\qquad S X_θ S^{-1}=Y_θ
\]
where Y_θ is the ordinary rotation around e₂, by conjugation of rotation axes by a proper rotation S. Hence the product of three D's is
\[
 X_{θ_1}Y_{θ_2}X_{θ_3}S.
\]
The standard x-y-x Euler decomposition spans all SO(3); a short proof: for arbitrary h∈SO(3), choose θ_2 so the first coordinate of Y_{θ_2} e₁ equals that of he₁. The two unit vectors then have equal radius around the e₁ axis, and a rotation X_{θ_1} can align them, including the pole cases when both are exactly ±e₁. Thus (X_{θ_1}Y_{θ_2})^{-1}h fixes e₁ and, being proper orthogonal, is some rotation X_{θ_3}. For a given g choose h=gS^{-1}. All g∈SO(3) therefore occur from our three allowed projection pairs. No density argument or rank approximation is required.

## 6. Recover the known faithful Pauli model fiberwise

The exact primary theorem we invoke is T. Banica and B. Collins, *Integration over the Pauli quantum group*, J. Geometry and Physics 58 (2008), DOI https://doi.org/10.1016/j.geomphys.2008.03.002, arXiv:math/0610041v4, Definition2.1 and Theorem4.1 (https://arxiv.org/pdf/math/0610041, pp5,13). It says the *-homomorphism
\[
 \Pi:C(S₄^+)\longrightarrow C(SU(2),B(M₂(\mathbb C))),
 \qquad \Pi_x(u_{ab})=P_{\tau_a x\tau_b}
\]
is faithful on the full universal C*-algebra; here τ_0=I,τ_1=X,τ_2=Y,τ_3=Z, and P_v is orthogonal projection on the line through unit vector v in the normalized Hilbert-Schmidt space M₂(C). Banica–Collins use quaternion units c=(I,iZ,iY,iX). Multiplying each τ by a scalar phase changes no rank-one projection, and simultaneously permuting the three nonzero labels induces a universal magic-matrix row/column permutation automorphism, so their faithful theorem applies exactly to the ordering used here.

We show explicitly that our fixed word matrices in §4 give the Walsh transform of their Pauli representation, thereby matching the original u generators and not merely their central characters.

Let χ_i(a) be the signs of conjugation τ_a τ_i τ_a=χ_i(a)τ_i, with χ_0(a)=1. This is exactly the unnormalized Hadamard 2H above. For a unitary x∈SU(2), the operators \mathcal L_i\mathcal R_j (i,j=0..3, with 0 meaning identity) form an orthogonal basis of B(M₂(C)) for the ordinary, unnormalized operator Hilbert-Schmidt trace: their norm² is4 and distinct pairs have trace inner product zero. For example under vectorization, left/right multiplication corresponds to τ_i⊗τ_j^T, and Pauli traces are orthogonal. Consequently
\[
 P_x=\tfrac14\sum_{i,j=0}^3 t_{ij}(x)\mathcal L_i\mathcal R_j,
 \qquad
 t_{ij}(x)=\langle x,\tau_i x\tau_j\rangle
          =\tfrac12\operatorname{Tr}(x^*\tau_i x\tau_j).
\]
The right side is real because it is a trace of two Hermitian matrices. (Using the other inner-product convention gives the same real number.) The projection onto τ_a xτ_b is obtained by conjugating P_x with the unitary \mathcal L_a\mathcal R_b; that conjugation multiplies each basis operator by χ_i(a)χ_j(b), since both Pauli families anticommute at distinct nonzero indices. Thus
\[
 [H\Pi_x(u)H]_{ij}
 =\tfrac14\sum_{a,b}\chi_i(a)\chi_j(b)P_{\tau_a x\tau_b}
 =t_{ij}(x)\mathcal L_i\mathcal R_j
\]
by orthogonality Σ_a χ_i(a)χ_k(a)=4δ_{ik} (all factors 1/4 cancel correctly: 16/(4·4)=1).

Here t_00=1 and t_i0=t_0j=0 for i,j>0. For the remaining 3×3, t_{ij}=the real orthogonal adjoint rotation matrix g_{ij} of x acting on the Hermitian traceless space, in Pauli basis: x τ_j x*=Σ_i g_{ij}τ_i. This matrix is in SO(3) (adjoint action preserves the real trace inner product, and det=+1 by continuity of connected SU(2)). As x ranges over SU(2), g is a proper rotation. For each such g, §5 produces real a_r,b_r; by (1) and §4 the actual tensor representation of Φ restricted to K has Walsh matrix unitarily equal to H\Pi_x(u)H. Conjugate by the scalar H, which satisfies H²=I, to obtain equality of every original u entry under these unitarily equivalent representations:
\[
 \Pi_x \simeq (\rho_{a,b}\circ Φ)|_K.
\]
K is invariant for every transformed entry and hence for the original entries and their adjoints, so restriction is a genuine *-representation, not a compression that might lose multiplicativity.

Finally, if z∈C(S₄⁺) satisfies Φ(z)=0, then for every x∈SU(2), the above representation implies \Pi_x(z)=0. Thus \Pi(z)=0, and Banica–Collins faithful theorem yields z=0. We have proved injectivity on the full universal C*-algebra. In fact the norm of Φ(z) equals ||z|| since every *-monomorphism of C*-algebras is isometric (or take supremum over these known faithful fibers). This is stronger than absence of separating polynomial in any degree. No extrapolation from the degree50 computation occurs.

For n>3, evaluating the extra last R factor at p=q=1 gives a fixed classical permutation matrix (swap labels 2 and 3), so the resulting image of the successive model is the preceding model precomposed with an invertible column-permutation automorphism of the universal magic algebra. Inductively all R^{⊥n}, n≥3, are faithful. Faroß–Weber Question2.5's requested successive separating polynomials therefore do not exist for any n≥3 (the n=1,2 examples remain as in their paper). For the formulation of their Theorem3.3 directly with the free-algebra ideal I₄, the algebraic identification is also exact: the algebraic quotient C⟨u_ij⟩/I₄ with u_ij*=u_ij is a Hopf *-algebra with coproduct Δ(u_ij)=Σ_k u_ik⊗u_kj, counit ε(u_ij)=δ_ij and transpose antipode S(u_ij)=u_ji extended anti-multiplicatively. These preserve the given row/column magic relations (the tensor product of magic matrices is magic); the antipode identities follow from row and column orthogonality and sums. The generator matrix is unitary, and every monomial is a matrix coefficient of a finite tensor power of that unitary corepresentation (ordered tensor product of leg unitaries), so the algebra is a CQG algebra. Dijkhuizen–Koornwinder, *CQG algebras: a direct algebraic approach to compact quantum groups*, Lett. Math. Phys. 32 (1994), 315–330, arXiv:hep-th/9406042, Theorems3.10,4.4,4.6, prove that its universal C*-seminorm is an actual norm; its universal C*-completion is exactly C(S₄⁺) by the identical magic-generator universal property. Hence the algebraic quotient injects in C(S₄⁺). Therefore P(M)=0 implies P∈I₄ as well, for arbitrary degree. This removes even the distinction between polynomial relations of the C*-algebra and the purely algebraic ideal.

## 7. Exact check of the finite Pauli sign table

The following finite certificate uses only multiplication of three-letter words and exponents of i modulo4, not numerical matrices. It verifies all nine L_iR_j=Q_ij modulo C=+1, all chirality identities, commuting L/R, and the four reduction pairs. The proof above is analytic only through the standard known faithful Pauli representation and Euler decomposition; no computational rank bound or approximation is used.

~~~js
const m={"XX":[0,"I"],"YY":[0,"I"],"ZZ":[0,"I"],"XY":[1,"Z"],"YZ":[1,"X"],"ZX":[1,"Y"],"YX":[3,"Z"],"ZY":[3,"X"],"XZ":[3,"Y"]};
function mul(a,b){let n=(a[0]+b[0])%4,s="";for(let k=0;k<3;k++){let x=a[1][k],y=b[1][k];if(x==="I")s+=y;else if(y==="I")s+=x;else{let [c,z]=m[x+y];n=(n+c)%4;s+=z}}return[n,s]}
const eq=(a,b)=>a[0]===b[0]&&a[1]===b[1];
const C=[0,"YZY"], I=[0,"III"], L=[[0,"IZY"],[0,"XXY"],[2,"ZXY"]],R=[[0,"YXX"],[0,"IIY"],[0,"IYX"]],Q=[[[0,"IXX"],[0,"IZI"],[2,"IXZ"]],[[0,"ZIZ"],[0,"XXI"],[0,"ZIX"]],[[0,"XIZ"],[2,"ZXI"],[0,"XIX"]]];
const eqC=(a,b)=>eq(a,b)||eq(mul(a,C),b);
const assert=(p,msg)=>{if(!p)throw Error(msg)};
for(let i=0;i<3;i++){
 assert(eq(mul(L[i],L[i]),I),"L²");assert(eq(mul(R[i],R[i]),I),"R²");
 assert(eq(mul(L[i],C),mul(C,L[i])),"L central");assert(eq(mul(R[i],C),mul(C,R[i])),"R central");
 assert(eqC(mul(L[i],L[(i+1)%3]),mul([1,"III"],L[(i+2)%3])),"L chirality");
 assert(eqC(mul(R[i],R[(i+1)%3]),mul([3,"III"],R[(i+2)%3])),"R chirality");
 for(let j=0;j<3;j++){
  assert(eq(mul(L[i],R[j]),mul(R[j],L[i])),"LR commute");
  assert(eqC(mul(L[i],R[j]),Q[i][j]),"Q identity");
  assert(eq(mul(Q[i][j],C),mul(C,Q[i][j])),"Q central");
 }
}
const P=[[[0,"XZX"],[2,"ZIZ"]],[[0,"XZZ"],[0,"ZIX"]],[[0,"ZZX"],[0,"XIZ"]],[[0,"ZZZ"],[2,"XIX"]]];
for(const [a,b] of P)assert(eq(a,mul(b,C)),"reduction pair");
console.log("PASS exact Pauli algebra");
~~~

The complete proof is independent of numerical calculations, finite-dimensional universal assumptions or absence of higher-degree relations. No Lean native compile or external endorsement claimed before independent audit.

