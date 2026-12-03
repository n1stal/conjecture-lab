import FullPencil
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.LinearAlgebra.Projection

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace AKW
noncomputable section
open scoped Matrix
open Matrix

def quad {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℝ) : ℝ := v ⬝ᵥ (A *ᵥ v)

theorem continuous_quad {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) : Continuous (quad A) := by
  exact continuous_id.dotProduct A.mulVecLin.continuous_of_finiteDimensional

theorem quad_scalar {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (c : ℝ) (v : Fin m → ℝ) :
    quad A (c • v) = c^2 * quad A v := by
  simp [quad, mulVec_smul, smul_dotProduct, dotProduct_smul, pow_two, mul_assoc]

theorem quad_drop_kernel {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (h : A.IsHermitian)
    {u : Fin m → ℝ} (hu : A *ᵥ u = 0) (w : Fin m → ℝ) :
    quad A (u+w) = quad A w := by
  have hc : u ⬝ᵥ A *ᵥ w = w ⬝ᵥ A *ᵥ u := by
    simpa only [star_trivial] using h.star_dotProduct_mulVec_comm u w
  simp [quad, mulVec_add, hu, add_dotProduct, hc]

/-- Spectrahedral support lemma: a Hermitian perturbation killing the PSD kernel is
bounded in absolute quadratic form by a single multiple of the PSD matrix. -/
theorem kernel_domination {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosSemidef)
    (hB : B.IsHermitian) (hk : ∀ v, A *ᵥ v = 0 → B *ᵥ v = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ v, |quad B v| ≤ C * quad A v := by
  let N := LinearMap.ker A.mulVecLin
  obtain ⟨K,hK⟩ := N.exists_isCompl
  let s := Metric.sphere (0 : Fin m → ℝ) 1 ∩ (K : Set (Fin m → ℝ))
  have hsc : IsCompact s := (isCompact_sphere _ _).inter_right K.isClosed_of_finiteDimensional
  have qa0 (v : Fin m → ℝ) : 0 ≤ quad A v := by
    simpa only [quad,star_trivial] using hA.dotProduct_mulVec_nonneg v
  have qaPos (v : Fin m → ℝ) (hv : v ∈ s) : 0 < quad A v := by
    apply lt_of_le_of_ne (qa0 v)
    intro hz
    have hz' : A *ᵥ v = 0 := hA.dotProduct_mulVec_zero_iff.mp (by
      simpa only [quad,star_trivial] using hz.symm)
    have hzero : v = 0 := Submodule.disjoint_def.mp hK.disjoint v hz' hv.2
    have hnorm : ‖v‖ = 1 := by simpa [Metric.mem_sphere] using hv.1
    simp [hzero] at hnorm
  have hh : ContinuousOn (fun v => quad B v / quad A v) s :=
    (continuous_quad B).continuousOn.div (continuous_quad A).continuousOn
      (fun v hv => (qaPos v hv).ne')
  obtain ⟨c,hc⟩ := hsc.exists_bound_of_continuousOn hh
  let C := max c 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have inSphere (v : Fin m → ℝ) (hv : v ∈ s) : |quad B v| ≤ C * quad A v := by
    have hle := (hc v hv).trans (le_max_left c 1)
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (qaPos v hv)] at hle
    exact (div_le_iff₀ (qaPos v hv)).mp hle
  have onK (v : Fin m → ℝ) (hv : v ∈ K) : |quad B v| ≤ C * quad A v := by
    by_cases he : v = 0
    · simp [he,quad]
    have nv : 0 < ‖v‖ := norm_pos_iff.mpr he
    have hv' : (‖v‖⁻¹ • v) ∈ s := by
      constructor
      · rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr nv), inv_mul_cancel₀ nv.ne']
      · exact K.smul_mem _ hv
    have hh' := inSphere _ hv'
    rw [quad_scalar,quad_scalar,abs_mul,abs_of_nonneg (sq_nonneg _),
        ← mul_assoc, mul_comm C _, mul_assoc] at hh'
    exact (mul_le_mul_iff_right₀ (sq_pos_of_pos (inv_pos.mpr nv))).mp hh'
  refine ⟨C,hC,?_⟩
  intro v
  obtain ⟨u,w,hu,_⟩ := Submodule.existsUnique_add_of_isCompl hK v
  have hau : A *ᵥ (u : Fin m → ℝ) = 0 := u.2
  rw [← hu, quad_drop_kernel hA.1 hau, quad_drop_kernel hB (hk _ hau)]
  exact onK w w.2

theorem psd_of_small_kernel_slope {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosSemidef)
    (hB : B.IsHermitian) (hk : ∀ v, A *ᵥ v = 0 → B *ᵥ v = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| ≤ δ → (A + t • B).PosSemidef := by
  obtain ⟨C,hC,hbound⟩ := kernel_domination hA hB hk
  refine ⟨1/C, by positivity, ?_⟩
  intro t ht; apply PosSemidef.of_dotProduct_mulVec_nonneg (hA.1.add (hB.smul (by simp [IsSelfAdjoint])))
  intro v
  have ha : 0 ≤ quad A v := by simpa only [quad,star_trivial] using hA.dotProduct_mulVec_nonneg v
  have hab : |t * quad B v| ≤ quad A v := calc
    _ = |t| * |quad B v| := abs_mul _ _
    _ ≤ (1/C) * (C * quad A v) := mul_le_mul ht (hbound v) (abs_nonneg _) (by positivity)
    _ = _ := by field_simp
  have := (abs_le.mp hab).1
  simp only [star_trivial, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  change 0 ≤ quad A v + t * quad B v
  linarith

#print axioms psd_of_small_kernel_slope
end
end AKW
