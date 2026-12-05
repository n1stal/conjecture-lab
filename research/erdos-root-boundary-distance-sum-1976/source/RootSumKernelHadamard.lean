module
public import Mathlib.Analysis.Matrix.LDL
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace Erdos1976RootSum
open Matrix Finset Complex
open scoped BigOperators Classical ComplexOrder
set_option maxHeartbeats 450000

/-- Diagonal entries of a congruence by a nonnegative diagonal matrix,
as actual nonnegative real sums. -/
lemma disk_gram_diagonal {n:ℕ}(L:Matrix (Fin n) (Fin n) ℂ)
    (d:Fin n→ℂ)(hd:∀j,0≤d j)(i:Fin n):
    (L*Matrix.diagonal d*Lᴴ) i i =
      ((∑j,‖L i j‖^2*‖d j‖:ℝ):ℂ):=by
  rw [Matrix.mul_apply,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mul_diagonal,Matrix.conjTranspose_apply]
  have hdj:d j=(‖d j‖:ℂ):=Complex.eq_coe_norm_of_nonneg (hd j)
  have hnorm: L i j*star (L i j)=(‖L i j‖^2:ℝ):=by
    change L i j*(starRingEnd ℂ) (L i j)=(‖L i j‖^2:ℝ)
    rw [Complex.ofReal_pow]
    exact Complex.mul_conj' _
  calc
    _=(L i j*star (L i j))*(‖d j‖:ℂ):=by nth_rw 1 [hdj]; ring
    _=_:=by rw [hnorm,Complex.ofReal_mul]

/-- Exact norm of a positive diagonal-entry sum. -/
lemma disk_gram_diagonal_norm {n:ℕ}(L:Matrix (Fin n) (Fin n) ℂ)
    (d:Fin n→ℂ)(hd:∀j,0≤d j)(i:Fin n):
    ‖(L*Matrix.diagonal d*Lᴴ) i i‖ =
      ∑j,‖L i j‖^2*‖d j‖:=by
  rw [disk_gram_diagonal L d hd i,Complex.norm_of_nonneg]
  exact Finset.sum_nonneg (fun j _=>by positivity)

/-- Positivity of the diagonal factor in the pinned LDL decomposition. -/
lemma disk_ldl_diagonal_pos {n:ℕ}{K:Matrix (Fin n) (Fin n) ℂ}
    (hK:K.PosDef)(i:Fin n):0<LDL.diagEntries hK i:=by
  letI := LDL.invertibleLowerInv hK
  have hc:IsUnit (LDL.lowerInv hK):=isUnit_of_invertible _
  have hD:(LDL.diag hK).PosDef:=by
    rw [LDL.diag_eq_lowerInv_conj hK,←star_eq_conjTranspose]
    exact hc.posDef_star_right_conjugate_iff.mpr hK
  have h:= hD.diag_pos (i:=i)
  simpa only [LDL.diag,Matrix.diagonal_apply_eq] using h

/-- The norm-Hadamard determinant inequality for a true complex Hermitian
positive definite matrix, obtained directly from its LDL decomposition. -/
theorem disk_hadamard_posDef {n:ℕ}{A:Matrix (Fin n) (Fin n) ℂ}
    (hA:A.PosDef):‖A.det‖≤∏i,‖A i i‖:=by
  let L:=LDL.lower hA
  let d:=LDL.diagEntries hA
  have hd:∀i,0≤d i:=fun i=>(disk_ldl_diagonal_pos hA i).le
  have he:L*Matrix.diagonal d*Lᴴ=A:=LDL.lower_conj_diag hA
  have hdet:‖A.det‖=∏ i,‖L i i‖^2*‖d i‖:=by
    rw [←he,Matrix.det_mul,Matrix.det_mul,Matrix.det_conjTranspose,
      Matrix.det_of_isLowerTriangular L (LDL.isLowerTriangular_lower hA),
      Matrix.det_diagonal,norm_mul,norm_mul,norm_star,norm_prod,norm_prod]
    rw [show (∏i,‖L i i‖)*(∏i,‖d i‖)*(∏i,‖L i i‖)=
        ((∏i,‖L i i‖)*(∏i,‖L i i‖))*(∏i,‖d i‖) by ring,
      ←Finset.prod_mul_distrib,←Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i _=>by ring)
  rw [hdet]
  apply Finset.prod_le_prod₀
  · intro i _
    positivity
  · intro i _
    rw [←he,disk_gram_diagonal_norm L d hd]
    exact Finset.single_le_sum (f:=fun j:Fin n=>‖L i j‖^2*‖d j‖)
      (fun j _=>by positivity) (Finset.mem_univ i)

/-- If two lower triangular matrices are multiplied, only the diagonal
pair contributes to a diagonal entry. -/
lemma disk_lower_mul_diagonal {n:ℕ}{C L:Matrix (Fin n) (Fin n) ℂ}
    (hC:C.IsLowerTriangular)(hL:L.IsLowerTriangular)(i:Fin n):
    (C*L) i i=C i i*L i i:=by
  rw [Matrix.mul_apply,Finset.sum_eq_single i]
  · intro j hj hji
    rcases lt_or_gt_of_ne hji with hlt|hgt
    · rw [hL (show OrderDual.toDual i < OrderDual.toDual j from hlt),mul_zero]
    · rw [hC (show OrderDual.toDual j < OrderDual.toDual i from hgt),zero_mul]
  · simp

/-- A diagonal similarity under an invertible lower-triangular transform
preserves each original diagonal entry. -/
lemma disk_similarity_diagonal {n:ℕ}{C L:Matrix (Fin n) (Fin n) ℂ}
    (hC:C.IsLowerTriangular)(hL:L.IsLowerTriangular)(hCL:C*L=1)
    (d:Fin n→ℂ)(i:Fin n):
    (C*Matrix.diagonal d*L) i i=d i:=by
  have hd:(Matrix.diagonal d).IsLowerTriangular:=Matrix.blockTriangular_diagonal _
  rw [disk_lower_mul_diagonal (hC.mul hd) hL,Matrix.mul_diagonal]
  have he:C i i*L i i=1:=by
    rw [←disk_lower_mul_diagonal hC hL,hCL,Matrix.one_apply_eq]
  calc
    _=d i*(C i i*L i i):=by ring
    _=_:=by rw [he,mul_one]

#print axioms disk_hadamard_posDef
#print axioms disk_similarity_diagonal
end Erdos1976RootSum
