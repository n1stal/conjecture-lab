module
public import NormingPolynomial
public import Mathlib.Analysis.Complex.Basic

@[expose] public section
noncomputable section
namespace ErdosDiscreteNorm
open Polynomial Finset Set
open scoped BigOperators Matrix

theorem natDegree_le_of_degreeLT {F : Type*} [Field F] {D : ℕ} {P : Polynomial F}
    (hp : P ∈ Polynomial.degreeLT F (D+1)) : P.natDegree ≤ D := by
  by_cases h0 : P = 0
  · simp [h0]
  · have h := (Polynomial.natDegree_lt_iff_degree_lt h0).2
      (Polynomial.mem_degreeLT.mp hp)
    omega

/-- The actual real-coefficient polynomial obtained after rotating a complex
polynomial's phase. The finite coefficient equivalence ensures the original
native degree constraint, without a proxy function space. -/
def phaseRealPoly (D : ℕ) (u : ℂ) (P : Polynomial ℂ) :
    Polynomial.degreeLT ℝ (D+1) :=
  (Polynomial.degreeLTEquiv ℝ (D+1)).symm
    (fun i => (u*P.coeff i.val).re)

theorem phaseRealPoly_eval {D : ℕ} (u : ℂ) (P : Polynomial ℂ)
    (hp : P ∈ Polynomial.degreeLT ℂ (D+1)) (x : ℝ) :
    (phaseRealPoly D u P : Polynomial ℝ).eval x =
      (u*P.eval (x:ℂ)).re := by
  rw [Polynomial.eval_eq_sum_degreeLTEquiv (phaseRealPoly D u P).property x,
    Polynomial.eval_eq_sum_degreeLTEquiv hp (x:ℂ)]
  have hQ : (⟨↑(phaseRealPoly D u P),(phaseRealPoly D u P).property⟩ :
      Polynomial.degreeLT ℝ (D+1)) = phaseRealPoly D u P := Subtype.ext rfl
  rw [hQ,phaseRealPoly,LinearEquiv.apply_symm_apply]
  change (∑ i : Fin (D+1), (u*P.coeff i.val).re*x^i.val) =
    (u*(∑ i : Fin (D+1),P.coeff i.val*(x:ℂ)^i.val)).re
  rw [Finset.mul_sum]
  have hsum : (∑ i : Fin (D+1),u*(P.coeff i.val*(x:ℂ)^i.val)).re =
      ∑ i : Fin (D+1),(u*(P.coeff i.val*(x:ℂ)^i.val)).re := by
    exact map_sum Complex.reLm _ _
  rw [hsum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_assoc,← Complex.ofReal_pow]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

/-- A unit phase makes any nonzero complex value positive real. -/
theorem exists_unit_phase (z : ℂ) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ (u*z).re = ‖z‖ := by
  by_cases hz : z = 0
  · exact ⟨1,by simp,by simp [hz]⟩
  let u : ℂ := star z/(‖z‖:ℂ)
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hzcast : (‖z‖:ℂ) ≠ 0 := by exact_mod_cast hzpos.ne'
  have hu : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_div, Complex.star_def, Complex.norm_conj, Complex.norm_of_nonneg (norm_nonneg z)]
    exact div_self hzpos.ne'
  have hp : u*z = (‖z‖:ℂ) := by
    dsimp only [u]
    rw [div_mul_eq_mul_div, Complex.star_def, Complex.conj_mul']
    apply (div_eq_iff hzcast).2
    ring
  refine ⟨u,hu,?_⟩
  rw [hp,Complex.ofReal_re]

/-- For real coordinates, coefficient real-part extraction after a unit
rotation never increases the absolute sample values, and preserves the
full modulus at the designated extremal point. -/
theorem real_polynomial_from_complex {N D : ℕ} (nodes : Fin N → ℝ)
    (P : Polynomial ℂ) (hp : P ∈ Polynomial.degreeLT ℂ (D+1))
    (hP : ∀ i, ‖P.eval (nodes i:ℂ)‖ ≤ 1) (x : ℝ) :
    ∃ Q : Polynomial ℝ, Q.natDegree ≤ D ∧
      (∀ i, |Q.eval (nodes i)| ≤ 1) ∧
      Q.eval x = ‖P.eval (x:ℂ)‖ := by
  obtain ⟨u,hu,huval⟩ := exists_unit_phase (P.eval (x:ℂ))
  let Q := phaseRealPoly D u P
  refine ⟨Q,natDegree_le_of_degreeLT Q.property,?_,?_⟩
  · intro i
    change |(phaseRealPoly D u P : Polynomial ℝ).eval (nodes i)| ≤ 1
    rw [phaseRealPoly_eval u P hp]
    calc
      _ ≤ ‖u*P.eval (nodes i:ℂ)‖ := Complex.abs_re_le_norm _
      _ = ‖P.eval (nodes i:ℂ)‖ := by rw [norm_mul,hu,one_mul]
      _ ≤ 1 := hP i
  · exact (phaseRealPoly_eval u P hp x).trans huval

end ErdosDiscreteNorm
