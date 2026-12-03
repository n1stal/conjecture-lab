module
public import BallInfimum

@[expose] public section
open Matrix Finset
open scoped ComplexOrder ComplexConjugate BigOperators
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace PPTBoundary
noncomputable section

/-- The only possible limiting trace-one detector at an insphere contact. -/
def mirror {K : Type*} [Fintype K] [DecidableEq K] (X : Matrix K K ℂ) :=
  1 - ((Fintype.card K : ℝ)-1) • X

/-- Exact Frobenius stability identity, using the actual real trace pairing. -/
theorem mirror_trace_identity {K : Type*} [Fintype K] [DecidableEq K] {X W : Matrix K K ℂ}
    (hX : X.IsHermitian) (hW : W.IsHermitian) (tx : X.trace=1) (tw : W.trace=1) :
    hsDistSq W (mirror X) = purity W - 1 +
      ((Fintype.card K:ℝ)-1)^2 * purity X - ((Fintype.card K:ℝ)-1)
      + 2*((Fintype.card K:ℝ)-1)*(X*W).trace.re := by
  let c : ℝ := (Fintype.card K:ℝ)-1
  have hm : (mirror X).IsHermitian := by
    unfold mirror Matrix.IsHermitian
    simp [hX.eq]
  rw [hsDistSq,(hW.sub hm).eq]
  change ((W-(1-c • X))*(W-(1-c • X))).trace.re=_
  simp only [sub_mul,mul_sub,mul_smul_comm,smul_mul_assoc,mul_one,one_mul,trace_sub,
    trace_smul,tx,tw,Matrix.trace_one,Complex.sub_re,Complex.smul_re,Complex.one_re,
    Complex.natCast_re]
  rw [Matrix.trace_mul_comm W X]
  unfold purity; dsimp [c]; ring

theorem normalized_witness_proximity {m n : ℕ} {X W : Matrix (Fin m×Fin n) (Fin m×Fin n) ℂ}
    (hD : 1 < ((m*n:ℕ):ℝ)) (hX : X.IsHermitian) (hW : W.IsHermitian)
    (tx : X.trace=1) (tw : W.trace=1) (hw : D5.S3.Resource.CompositeCones.blockPositive W)
    (hneg : (X*W).trace.re < 0) :
    hsDistSq W (mirror X) <
     (((m*n:ℕ):ℝ)-1)^2 * (purity X - (((m*n:ℕ):ℝ)-1)⁻¹) := by
  let d : ℝ := ((m*n:ℕ):ℝ)
  have hc : (d-1)≠0 := by dsimp [d]; linarith
  have hi : (d-1)^2*(d-1)⁻¹=d-1 := by rw [pow_two,mul_assoc,mul_inv_cancel₀ hc,mul_one]
  have hf := (D5.S3.Quantum.Entanglement.AbsoluteSeparability.GurvitsBarnumBall.frobSq_le_trace_sq_of_blockPositive W hW hw).2
  rw [← hsNormSq_sum,hW.eq,tw] at hf
  change purity W ≤ (1:ℝ)^2 at hf
  rw [mirror_trace_identity hX hW tx tw]
  simp only [Fintype.card_prod,Fintype.card_fin]
  change purity W-1+(d-1)^2*purity X-(d-1)+2*(d-1)*(X*W).trace.re < (d-1)^2*(purity X-(d-1)⁻¹)
  rw [mul_sub ((d-1)^2) (purity X),hi]
  have hp : (d-1)*(X*W).trace.re < 0 := mul_neg_of_pos_of_neg (sub_pos.mpr hD) hneg
  nlinarith only [hf,hp]

#print axioms normalized_witness_proximity
end
end PPTBoundary
