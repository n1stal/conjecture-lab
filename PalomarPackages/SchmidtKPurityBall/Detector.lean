module
public import TangentIdentity

@[expose] public section
open Matrix Finset
open D5.S3.Resource.CompositeCones D5.S3.Resource.CompositeConeDuality
open D5.S3.Resource.EntanglementWitnessExists
open scoped ComplexOrder ComplexConjugate BigOperators
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
namespace PPTBoundary
noncomputable section

/-- Hermitian-part identities adapted from the Omega Institute's Apache-2.0
GurvitsBarnumBall.lean pinned in THIRD_PARTY.md. -/
private theorem detectorQuadraticAdj {ι : Type*} [Fintype ι]
    (W : Matrix ι ι ℂ) (x : ι → ℂ) :
    star x ⬝ᵥ (Wᴴ *ᵥ x) = star (star x ⬝ᵥ (W *ᵥ x)) := by
  rw [mulVec_conjTranspose,dotProduct_star,star_star,← dotProduct_mulVec]

private theorem detectorQuadraticReal {ι : Type*} [Fintype ι]
    (W : Matrix ι ι ℂ) (x : ι → ℂ) :
    (star x ⬝ᵥ ((realPart W : Matrix ι ι ℂ) *ᵥ x)).re =
    (star x ⬝ᵥ (W *ᵥ x)).re := by
  simp only [realPart_apply_coe,Matrix.star_eq_conjTranspose,smul_mulVec,add_mulVec,
    dotProduct_smul,dotProduct_add]
  rw [detectorQuadraticAdj]
  norm_num [Complex.mul_re]
  ring

private theorem detectorPairReal {m n : ℕ} (X W : Matrix (Fin m×Fin n) (Fin m×Fin n) ℂ)
    (h : X.IsHermitian) :
    pairing X (realPart W : Matrix (Fin m×Fin n) (Fin m×Fin n) ℂ) = pairing X W := by
  have ha : pairing X Wᴴ = pairing X W := by
    unfold pairing; change (Xᴴ*Wᴴ).trace.re=(Xᴴ*W).trace.re
    rw [← Matrix.conjTranspose_mul,Matrix.trace_conjTranspose]
    simp only [Complex.star_def,Complex.conj_re]
    rw [Matrix.trace_mul_comm,h.eq]
  unfold pairing at ha ⊢
  simp only [realPart_apply_coe, Matrix.star_eq_conjTranspose, Matrix.mul_smul, Matrix.mul_add,
    Matrix.trace_smul, Matrix.trace_add]
  norm_num [Complex.mul_re]
  change (Xᴴ*Wᴴ).trace.re=(Xᴴ*W).trace.re at ha
  rw [ha]; ring

/-- Every genuinely entangled density has a normalized, Hermitian detecting witness
that is nonnegative on all product vectors. -/
theorem normalized_detector_exists {m n : ℕ} {X : Matrix (Fin m×Fin n) (Fin m×Fin n) ℂ}
    (hx : X.PosSemidef) (hns : ¬Separable X) :
    ∃ W : Matrix (Fin m×Fin n) (Fin m×Fin n) ℂ,
      W.IsHermitian ∧ W.trace=1 ∧ blockPositive W ∧ (X*W).trace.re<0 := by
  have hnot : ¬ separableCone X := fun h => hns (mixedProducts_imp_separable h)
  obtain ⟨V,hV,hneg⟩ := exists_entanglementWitness X hx hnot
  let H : Matrix (Fin m×Fin n) (Fin m×Fin n) ℂ := realPart V
  have hh : H.IsHermitian := (realPart V).property.isHermitian
  have hp : blockPositive H := by
    intro a b
    change 0 ≤ Complex.re _
    unfold H
    rw [detectorQuadraticReal]
    exact hV a b
  have hn' : pairing X H < 0 := by simpa [H,detectorPairReal X V hx.isHermitian] using hneg
  have hn : (X*H).trace.re < 0 := by
    change (Xᴴ*H).trace.re < 0 at hn'
    rwa [hx.isHermitian.eq] at hn'
  have ht := D5.S3.Quantum.Entanglement.AbsoluteSeparability.GurvitsBarnumBall.frobSq_le_trace_sq_of_blockPositive H hh hp
  have htpos : 0 < H.trace.re := by
    by_contra! hz
    have he := le_antisymm hz ht.1
    have hf := ht.2
    rw [he,zero_pow (by decide)] at hf
    have hzero := le_antisymm hf (sum_nonneg (fun i _ => sum_nonneg (fun j _ => sq_nonneg ‖H i j‖)))
    have hH0 : H=0 := by
      ext i j
      have hi := (sum_eq_zero_iff_of_nonneg (fun i _ => sum_nonneg (fun j _ => sq_nonneg ‖H i j‖))).mp hzero i (mem_univ _)
      have hj := (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖H i j‖)).mp hi j (mem_univ _)
      simpa using hj
    simp [hH0] at hn
  have htrace : H.trace = (H.trace.re:ℂ) := by
    have hj : star H.trace = H.trace := by rw [← Matrix.trace_conjTranspose,hh.eq]
    apply Complex.ext <;> simp [Complex.conj_eq_iff_im.mp hj]
  let c : ℝ := H.trace.re⁻¹
  have hc : 0 < c := inv_pos.mpr htpos
  refine ⟨c • H,?_,?_,?_,?_⟩
  · unfold Matrix.IsHermitian; simp [hh.eq]
  · rw [trace_smul,htrace]
    simp [c,Algebra.smul_def,htpos.ne']
  · intro a b
    have h := mul_nonneg hc.le (hp a b)
    simpa [Matrix.smul_mulVec,dotProduct_smul] using h
  · rw [mul_smul_comm,trace_smul,Complex.smul_re]; exact mul_neg_of_pos_of_neg hc hn

#print axioms normalized_detector_exists
end
end PPTBoundary
