module
public import RootSumKernelDeficitMatrixBase
public import Mathlib.Tactic.NoncommRing

@[expose] public section
noncomputable section
namespace Erdos1976RootSum
open Matrix Finset Complex
open scoped BigOperators Classical ComplexOrder
set_option maxHeartbeats 500000

/-- Sharp explicit loss at the second pivot, preserving the complete
determinant product. This is a quantitative refinement for the first
two ordered physical points, before taking limits. -/
theorem disk_det_contraction_second_deficit {n:ℕ}
    (K A:Matrix (Fin (n+2)) (Fin (n+2)) ℂ) (d:Fin (n+2)→ℂ)
    (hK:K.PosDef) (hA:A.PosDef) (hd:∀i,‖d i‖≤1)
    (hrel:A=K-Matrix.diagonal d*K*(Matrix.diagonal d)ᴴ):
    ‖A.det‖≤‖K.det‖*((1-‖d 1‖^2)-
      ‖d 1-d 0‖^2*‖K 1 0‖^2/(‖K 0 0‖*‖K 1 1‖-‖K 1 0‖^2))*
      (((Finset.univ : Finset (Fin (n+2))).erase 1).prod (fun i : Fin (n+2) => (1:ℝ) - ‖d i‖^2)):=by
  let C:=LDL.lowerInv hK
  let L:=LDL.lower hK
  let h:=LDL.diagEntries hK
  let H:=Matrix.diagonal h
  let D:=Matrix.diagonal d
  let E:=C*D*L
  let S:=C*A*Cᴴ
  letI : Invertible C:=LDL.invertibleLowerInv hK
  have hCunit:IsUnit C:=isUnit_of_invertible C
  have hCL:C*L=1:=by
    change C*C⁻¹=1
    exact Matrix.mul_inv_of_invertible (A:=C)
  have hCt:C.IsLowerTriangular:=LDL.isLowerTriangular_lowerInv hK
  have hLt:L.IsLowerTriangular:=LDL.isLowerTriangular_lower hK
  have hCK:C*K*Cᴴ=H:=(LDL.diag_eq_lowerInv_conj hK).symm
  have hLK:L*H*Lᴴ=K:=LDL.lower_conj_diag hK
  have hS:S.PosDef:=by
    change (C*A*Cᴴ).PosDef
    rw [←star_eq_conjTranspose]
    exact hCunit.posDef_star_right_conjugate_iff.mpr hA
  have hE (i:Fin (n+2)):E i i=d i:=disk_similarity_diagonal hCt hLt hCL d i
  have hSform:S=H-E*H*Eᴴ:=by
    change C*A*Cᴴ = _
    rw [hrel]
    change C*(K-D*K*Dᴴ)*Cᴴ=_
    calc
      _=C*K*Cᴴ-C*D*K*Dᴴ*Cᴴ:=by noncomm_ring
      _=H-E*H*Eᴴ:=by
        rw [hCK]
        rw [show C*D*K*Dᴴ*Cᴴ=E*H*Eᴴ by
          rw [←hLK]
          unfold E
          simp only [Matrix.conjTranspose_mul]
          noncomm_ring]
  let loss:ℝ:=‖d 1-d 0‖^2*‖K 1 0‖^2/
    (‖K 0 0‖*‖K 1 1‖-‖K 1 0‖^2)
  let f:Fin (n+2)→ℝ:=fun i=>if i=1 then (1-‖d i‖^2)-loss else 1-‖d i‖^2
  have hh (i:Fin (n+2)):0≤h i:=(disk_ldl_diagonal_pos hK i).le
  have hhpos (i:Fin (n+2)):0<‖h i‖:=norm_pos_iff.mpr ((disk_ldl_diagonal_pos hK i).ne')
  have hloss:loss*‖h 1‖=‖E 1 0‖^2*‖h 0‖:=by
    have he:=disk_ldl_second_loss K hK d
    change ‖E 1 0‖^2*‖h 0‖/‖h 1‖=loss at he
    rw [←he]
    field_simp [(hhpos 1).ne']
  have hdiag (i:Fin (n+2)):‖S i i‖≤f i*‖h i‖:=by
    have hval:S i i=H i i-(E*H*Eᴴ) i i:=by rw [hSform,Matrix.sub_apply]
    have hreal := congrArg Complex.re hval
    have hSreal: (S i i).re=‖S i i‖:=by
      have he:=congrArg Complex.re (Complex.eq_coe_norm_of_nonneg (hS.posSemidef.diag_nonneg (i:=i)))
      simpa using he
    have hhreal:(H i i).re=‖h i‖:=by
      rw [show H i i=h i by simp [H]]
      have he:=congrArg Complex.re (Complex.eq_coe_norm_of_nonneg (hh i))
      simpa only [Complex.ofReal_re] using he
    have hsum:(E*H*Eᴴ) i i=((∑j,‖E i j‖^2*‖h j‖:ℝ):ℂ):=
      disk_gram_diagonal E h hh i
    rw [Complex.sub_re,hSreal,hhreal,hsum,Complex.ofReal_re] at hreal
    by_cases hi:i=1
    · subst i
      let g:Fin (n+2)→ℝ:=fun j=>‖E 1 j‖^2*‖h j‖
      have htwo:g 0+g 1≤∑j,g j:=by
        have hm:(0:Fin (n+2))∈(univ:Finset (Fin (n+2))).erase 1:=
          Finset.mem_erase.mpr ⟨Fin.zero_ne_one,Finset.mem_univ _⟩
        have hsingle:g 0≤∑j∈(univ:Finset (Fin (n+2))).erase 1,g j:=
          Finset.single_le_sum (f:=g) (fun j _=>by dsimp [g];positivity) hm
        calc
          _≤(∑j∈(univ:Finset (Fin (n+2))).erase 1,g j)+g 1:=
            add_le_add hsingle le_rfl
          _=_:=Finset.sum_erase_add _ _ (Finset.mem_univ (1:Fin (n+2)))
      change ‖E 1 0‖^2*‖h 0‖+‖E 1 1‖^2*‖h 1‖≤
        ∑j,‖E 1 j‖^2*‖h j‖ at htwo
      rw [hE 1,←hloss] at htwo
      simp only [f,if_pos rfl]
      linarith only [hreal,htwo]
    · have hsingle:‖E i i‖^2*‖h i‖≤∑j,‖E i j‖^2*‖h j‖:=
        Finset.single_le_sum (f:=fun j : Fin (n+2) => ‖E i j‖^2*‖h j‖)
          (fun j _=>by positivity) (Finset.mem_univ i)
      rw [hE i] at hsingle
      simp only [f,if_neg hi]
      linarith only [hreal,hsingle]
  have hdetS:‖S.det‖=‖C.det‖^2*‖A.det‖:=by
    unfold S
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_conjTranspose,norm_mul,norm_mul,norm_star]
    ring
  have hdetH:∏i,‖h i‖=‖C.det‖^2*‖K.det‖:=by
    have he:‖H.det‖=∏i,‖h i‖:=by
      unfold H
      rw [Matrix.det_diagonal,norm_prod]
    rw [←he,←hCK,Matrix.det_mul,Matrix.det_mul,Matrix.det_conjTranspose,
      norm_mul,norm_mul,norm_star]
    ring
  have hcpos:0<‖C.det‖:=norm_pos_iff.mpr (Matrix.isUnit_det_of_invertible C).ne_zero
  have hfprod:(∏i,f i)=f 1*(((Finset.univ : Finset (Fin (n+2))).erase 1).prod (fun i : Fin (n+2) => (1:ℝ) - ‖d i‖^2)):=by
    rw [←Finset.mul_prod_erase Finset.univ f (Finset.mem_univ (1:Fin (n+2)))]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    simp [f,(Finset.mem_erase.mp hi).1]
  apply le_of_mul_le_mul_left _ (pow_pos hcpos 2)
  calc
    _=‖S.det‖:=hdetS.symm
    _≤∏i,‖S i i‖:=disk_hadamard_posDef hS
    _≤∏i,f i*‖h i‖:=
      Finset.prod_le_prod₀ (fun _ _=>norm_nonneg _) (fun i _=>hdiag i)
    _=(∏i,f i)*(∏i,‖h i‖):=Finset.prod_mul_distrib
    _=_:=by
      rw [hfprod,hdetH]
      simp only [f,if_pos rfl,loss]
      ring

#print axioms disk_det_contraction_second_deficit
end Erdos1976RootSum
