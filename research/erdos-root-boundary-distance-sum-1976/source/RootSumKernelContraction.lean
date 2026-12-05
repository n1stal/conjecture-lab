module
public import RootSumKernelHadamard
public import Mathlib.Tactic.NoncommRing

@[expose] public section
noncomputable section
namespace Erdos1976RootSum
open Matrix Finset Complex
open scoped BigOperators Classical ComplexOrder
set_option maxHeartbeats 500000

/-- Determinant loss under a diagonal contraction, in any positive
definite Gram metric. The triangular LDL change of basis leaves the
diagonal of the conjugated contraction unchanged. -/
theorem disk_det_contraction {n:ℕ}
    (K A:Matrix (Fin n) (Fin n) ℂ)(d:Fin n→ℂ)
    (hK:K.PosDef)(hA:A.PosDef)(hd:∀i,‖d i‖≤1)
    (hrel:A=K-Matrix.diagonal d*K*(Matrix.diagonal d)ᴴ):
    ‖A.det‖≤‖K.det‖*((Finset.univ : Finset (Fin n)).prod (fun i : Fin n => (1:ℝ) - ‖d i‖ ^ 2)):=by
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
  have hE(i:Fin n):E i i=d i:=disk_similarity_diagonal hCt hLt hCL d i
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
  have hh(i:Fin n):0≤h i:=(disk_ldl_diagonal_pos hK i).le
  have hdiag(i:Fin n):‖S i i‖≤(1-‖d i‖^2)*‖h i‖:=by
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
    have hsingle:‖E i i‖^2*‖h i‖≤∑j,‖E i j‖^2*‖h j‖:=
      Finset.single_le_sum (f:=fun j:Fin n=>‖E i j‖^2*‖h j‖)
        (fun j _=>by positivity) (Finset.mem_univ i)
    rw [hE i] at hsingle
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
  apply le_of_mul_le_mul_left _ (pow_pos hcpos 2)
  calc
    _=‖S.det‖:=hdetS.symm
    _≤∏i,‖S i i‖:=disk_hadamard_posDef hS
    _≤∏i,(1-‖d i‖^2)*‖h i‖:=
      Finset.prod_le_prod₀ (fun _ _=>norm_nonneg _) (fun i _=>hdiag i)
    _=((Finset.univ : Finset (Fin n)).prod (fun i : Fin n => (1:ℝ) - ‖d i‖ ^ 2))*(∏i,‖h i‖):=Finset.prod_mul_distrib
    _=_:=by rw [hdetH];ring

#print axioms disk_det_contraction
end Erdos1976RootSum
