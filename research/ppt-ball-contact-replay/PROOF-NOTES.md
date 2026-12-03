# PPT entanglement accumulates at the Gurvits–Barnum ball (explicit 3×3 family, 03 December 2026)

**Working note, 03:33 UTC: the constructive upper bound (including strictly positive state and partial transpose) passed independent strict Lean 4.36 replay; the integrated 22-module proof now checks the literal infima and their nonattainment in every pair of local dimensions ≥3 (standard three axioms only). The final classification of all closest limiting states is a separate hand proof. Not peer-reviewed.** This is ordinary positive partial transpose, not absolute PPT. Check existing literature before any priority claim. It does not disprove or solve E19.

Write |ij⟩ for the standard product basis, Pᵢⱼ for its rank-one projector, and S(u,v)=|u⟩⟨v|+|v⟩⟨u| for distinct basis labels u,v. Let T={11,12,21,22}. For 0<t<1/2 put

    Rₜ = I + (4t²−1)P₀₀ − t(P₁₂+P₂₁) − 2t[S(00,11)+S(02,20)].
    Wₜ = P₀₀ + t² Σ_{u∈T} Pu + t[S(00,11)+S(02,20)].
    ρₜ = Rₜ / (8−2t+4t²).

**PPT.** Rₜ has a principal block [[4t²,−2t],[−2t,1]] on (00,11), which is a rank-one positive matrix, and [[1,−2t],[−2t,1]] on (02,20), positive since t<1/2. All remaining entries are diagonal and positive. Partial transpose on either subsystem replaces these pairs by (01,10) and (00,22), leaving exactly those same two block types on distinct subspaces. Thus Rₜ and Rₜ^Γ are positive semidefinite.

**Witness.** For local complex x,y set a=|x₀y₀|, b=√[(|x₁|²+|x₂|²)(|y₁|²+|y₂|²)]. The two off-diagonal contributions to (x⊗y)*Wₜ(x⊗y) have total magnitude ≤2ta(|x₁y₁|+|x₂y₂|)≤2tab by Cauchy–Schwarz. Its diagonal is a²+t²b², so Wₜ is block positive. Directly

    Tr(Wₜ Rₜ) = 4t² + t²(4−2t) − 8t² = −2t³ < 0.

Hence ρₜ is PPT entangled (therefore bound entangled). Its limit is ρ₀=(I−P₀₀)/8. This point has squared Hilbert–Schmidt distance 1/72 to I/9, the square of the Gurvits–Barnum radius. Thus the infimum of the purity over PPT entangled states is 1/8, or equivalently the HS-distance infimum to I/9 is 1/√72. It is not attained because the closed ball is separable. No Gurvits–Barnum theorem is required for the sharp constructive upper bound; its classical theorem supplies the lower bound.

**All m,n≥3.** Add the identity on the complementary product-basis coordinates outside the local 3×3 subspace (so the same formulas for R hold with I=Iₘₙ); extend W by zero using the local embedding P_A⊗P_B. The same positivity, partial transpose, block positivity and trace pairing proofs apply. The normalized limit is (I−P₀₀)/(mn−1). Thus the exact respective infima are 1/(mn−1) and 1/√[mn(mn−1)]. Optionally mix Rₜ with sufficiently small positive I to make it positive definite with positive definite partial transpose without losing the strict negative pairing. The 2×n case is not treated.

**Source context.** Gurvits–Barnum (2002), arXiv:quant-ph/0204159, largest separable ball. Bandyopadhyay–Roychowdhury (2004), arXiv:quant-ph/0302043, ask the conceptual question of how distillable or bound entanglement occurs next to this ball, and construct NPT examples; their paper does not identify this result as a named standalone conjecture. Banerjee–Patel–Panigrahi's 2017 arXiv:1708.03885v2 speculates about a larger PPT-entanglement distance, but **the 2019 journal version changed its title and point to the boundary of the PPT set**. Do not call this a correction to, or disproof of, the peer-reviewed 2019 paper. Search contemporary and earlier direct or implicit constructions before treating the explicit family as original.

### Prior construction and what differs
Marek Miller and Robert Olkiewicz, [Stable subspaces of positive maps of matrix algebras, Eqs. (3.28) and (3.31)](https://arxiv.org/pdf/1412.7469), already give the indecomposable witness and a fixed, two-coherence qutrit PPT-entangled seed. Marcin Marciniak and Adam Rutkowski, [Merging of positive maps, examples 3.4/3.5 and Prop. 4.18, Eq. (4.79)](https://arxiv.org/pdf/1605.02219), give the same seed Z (unnormalized), up to relabeling, when both canonical splitting dimensions are one. Further credit: Rutkowski, Sarbicki and Chruściński, [A class of bistochastic positive optimal maps in M_d(C), Prop. 2](https://arxiv.org/abs/1505.07854), generalize the seed construction. In the 3 by 3 system put F=A⊗A with A=diag(√(2t),1,1). Then exactly
$$
R_t=F Z F+(1-2t)(P_{01}+P_{02}+P_{10}+P_{20})+(1-t)(P_{12}+P_{21}).
$$
Here Z is 0 on the 12,21 diagonal entries and 1 on the other seven diagonal entries, with offdiagonal entries −1 on the pairs (00,11) and (02,20). Its normalized purity is 11/49, not the 1/8 ball contact. In the vacuum-as-0 coordinates Miller–Olkiewicz Eq. (3.28) has the form W at parameter 1/√2. All our W_t are invertibly locally filtered and scaled copies of this witness (in particular FW_tF=4t²W_{1/2}). Thus the witness and sparsity pattern are not new. The candidate advance is precisely the choice of a filter AND a separable diagonal fill that reaches the closed separability ball in the limit while keeping a strict negative witness. In dimensions greater than 3×3 also add the identity on complementary product-basis coordinates. For a strictly positive version add t⁴I before normalizing: the negative pairing becomes −2t³+t⁴(1+4t²)<0 for 0<t≤1/2.
Banerjee–Patel–Panigrahi's [final published version, QIP 18, 296 (2019)](https://doi.org/10.1007/s11128-019-2411-6) is about the boundary of the **PPT set**, not the closest PPT entangled states. No claim to refute that paper.

### Exactly which parts of the ball are approached? (hand proof only)
Let m,n≥3 and D=mn. Among ordinary PPT entangled states the Euclidean closest points **in their closure** are exactly
$$
  (I-|a⊗b⟩⟨a⊗b|)/(D-1)
$$
over unit local a,b. To see necessity, let ρ_j be PPT entangled and converge to a point with Tr ρ²=1/(D−1). By normalized block-positive witness compactness and its equality classification in the accompanying purity-collar proof, the limit is either (I−Q)/(D−1) or (I−Q^Γ)/(D−1) for rank-one Q. If Q were entangled, in the first case apply Part A of the entangled-kernel neighborhood argument to (D−1)ρ_j, which is positive; in the second apply it to (D−1)ρ_j^Γ, also positive. In either case the sequence is eventually separable, a contradiction. If Q is a product projector, both alternatives describe product-complement states because partial transpose conjugates one local vector. Conversely the displayed sparse family realizes the 00 complement; conjugation by product unitaries carries it to every other product-complement point, preserving the state, PPT, full-rank, entanglement and distance properties. This sharper contact classification has independent paper proof ingredients; no Lean claim for this converse classification. Chen–Đoković’s work on induced maximal faces ([2015](https://arxiv.org/abs/1404.0738), [dimension formula](https://arxiv.org/abs/1501.00745)) is relevant prior geometry and should be cited; its full novelty relationship needs careful check. This notation describes Hilbert–Schmidt metric and finite complex systems, not trace distance, operational rates, generic states, absolute PPT, or a general 2×n result.
