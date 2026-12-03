import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option linter.unusedSimpArgs false
open scoped BigOperators
namespace AKW
noncomputable section
variable {I : Type*} [Fintype I]

def mass (x : I → ℝ) : ℝ := ∑ i, x i
def normed (x : I → ℝ) : I → ℝ := fun i => x i / mass x
def slice (C : Set (I → ℝ)) : Set (I → ℝ) := {x | x ∈ C ∧ mass x = 1}
def PosScale (C : Set (I → ℝ)) : Prop :=
  ∀ ⦃x⦄, x ∈ C → ∀ ⦃t : ℝ⦄, 0 < t → (fun i => t * x i) ∈ C

theorem mass_smul (t : ℝ) (x : I → ℝ) :
    mass (fun i => t * x i) = t * mass x := by simp [mass, Finset.mul_sum]

theorem mass_chord (a b : ℝ) (y z : I → ℝ) :
    mass (fun i => a * y i + b * z i) = a * mass y + b * mass z := by
  simp [mass, Finset.sum_add_distrib, Finset.mul_sum]

theorem normed_mem {C : Set (I → ℝ)} (hC : PosScale C)
    {x : I → ℝ} (hx : x ∈ C) (hm : 0 < mass x) : normed x ∈ slice C := by
  refine ⟨?_, ?_⟩
  · change (fun i => x i / mass x) ∈ C
    simpa only [div_eq_inv_mul] using hC hx (inv_pos.mpr hm)
  · change (∑ i, x i / mass x) = 1
    rw [← Finset.sum_div]; exact div_self hm.ne'

theorem normed_of_mass_one {x : I → ℝ} (h : mass x = 1) : normed x = x := by
  funext i; simp [normed, h]

/-- An unnormalised chord projects to a genuine chord with rescaled positive weights. -/
theorem extreme_normalized_chord {C : Set (I → ℝ)} (hC : PosScale C)
    {x y z : I → ℝ} (hy : y ∈ C) (hz : z ∈ C)
    (mx : 0 < mass x) (my : 0 < mass y) (mz : 0 < mass z)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : ∀ i, a * y i + b * z i = x i)
    (he : normed x ∈ (slice C).extremePoints ℝ) :
    normed y = normed x ∧ normed z = normed x := by
  have hm : a * mass y + b * mass z = mass x := by
    rw [← mass_chord]; exact congrArg mass (funext h)
  refine (mem_extremePoints.mp he).2 _ (normed_mem hC hy my) _ (normed_mem hC hz mz) ?_
  refine ⟨a * mass y / mass x, b * mass z / mass x, by positivity, by positivity, ?_, ?_⟩
  · rw [← add_div, hm, div_self mx.ne']
  · funext i
    change (a * mass y / mass x) * (y i / mass y) +
      (b * mass z / mass x) * (z i / mass z) = x i / mass x
    field_simp [mx.ne', my.ne', mz.ne']
    exact h i

theorem eq_scale_of_normed_eq {x y : I → ℝ} (mx : 0 < mass x) (my : 0 < mass y)
    (h : normed y = normed x) (i : I) : y i = (mass y / mass x) * x i := by
  have hc := congrFun h i
  change y i / mass y = x i / mass x at hc
  have hp := (div_eq_div_iff my.ne' mx.ne').mp hc
  field_simp [mx.ne']; linarith

theorem eq_of_const_ratio {u v : I → ℝ} (mu : mass u = 1) (mv : mass v = 1)
    {t : ℝ} (h : ∀ i, u i = t * v i) : u = v := by
  have hfun : u = (fun i => t * v i) := funext h
  have ht : t = 1 := by
    have := congrArg mass hfun
    rw [mu, mass_smul, mv, mul_one] at this
    exact this.symm
  simpa [ht] using hfun

theorem eq_of_lower_chord {a b x y v w : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : x ≤ y) (hv : v ≤ w) (he : a*x+b*v = a*y+b*w) : x = y := by
  by_contra hn
  have hp := mul_lt_mul_of_pos_left (lt_of_le_of_ne hx hn) ha
  have hq := mul_le_mul_of_nonneg_left hv hb.le
  linarith

end
end AKW
