module
public import KLRPolynomialBase
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

@[expose] public section
noncomputable section
namespace KLR2025
open Polynomial Finset MeasureTheory Metric
open scoped BigOperators Classical ENNReal

/-- Literal strict polynomial lemniscate in the complex plane. -/
def evalLemSet (P:Polynomial ℂ) (t:ℝ) : Set ℂ := {z| ‖P.eval z‖<t}

/-- Actual planar Lebesgue measure, as a real number for finite sublevel sets. -/
def evalLemArea (P:Polynomial ℂ) (t:ℝ) : ℝ :=
  (volume (evalLemSet P t)).toReal

theorem evalLemSet_open (P:Polynomial ℂ) (t:ℝ) : IsOpen (evalLemSet P t) :=
  isOpen_lt P.continuous.norm continuous_const

theorem evalLemSet_mono (P:Polynomial ℂ) {s t:ℝ} (h:s≤t) :
    evalLemSet P s⊆evalLemSet P t := fun z hz=>lt_of_lt_of_le hz h

theorem evalLemSet_disk_subset {n:ℕ} {a:Fin n→ℂ} (ha:∀i,‖a i‖≤1)
    {t:ℝ} (ht:t≤1) : evalLemSet (rootPolynomial a) t⊆Metric.ball 0 2 := by
  intro z hz
  change ‖(rootPolynomial a).eval z‖<t at hz
  rw [rootPolynomial_norm] at hz
  by_contra hn
  have hz2:2≤‖z‖:=by simpa [Metric.mem_ball,dist_zero_right] using hn
  have hprod : (∏ i:Fin n,(1:ℝ))≤∏i,‖z-a i‖ := by
    apply Finset.prod_le_prod₀
    · intro i _
      norm_num
    · intro i _
      have htri : ‖z‖≤‖z-a i‖+‖a i‖ := by
        simpa only [sub_add_cancel] using norm_add_le (z-a i) (a i)
      linarith [ha i]
  simp only [Finset.prod_const_one] at hprod
  linarith

theorem evalLemSet_disk_finite {n:ℕ} {a:Fin n→ℂ} (ha:∀i,‖a i‖≤1)
    {t:ℝ} (ht:t≤1) : volume (evalLemSet (rootPolynomial a) t)≠⊤ := by
  have hle:=measure_mono (μ:=volume) (evalLemSet_disk_subset ha ht)
  have hb:volume (Metric.ball (0:ℂ) 2)<⊤:=measure_ball_lt_top
  exact ne_of_lt (hle.trans_lt hb)

theorem evalLemArea_mono {P:Polynomial ℂ} {s t:ℝ} (h:s≤t)
    (hfin:volume (evalLemSet P t)≠⊤) :
    evalLemArea P s≤evalLemArea P t := by
  unfold evalLemArea
  exact ENNReal.toReal_mono hfin (measure_mono (evalLemSet_mono P h))

theorem volume_ball_real (z:ℂ) {r:ℝ} (hr:0≤r) :
    (volume (Metric.ball z r)).toReal=Real.pi*r^2 := by
  rw [Complex.volume_ball,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal hr]
  simp [mul_comm]

theorem ball_area_lower {P:Polynomial ℂ} {t r:ℝ} {c:ℂ} (hr:0≤r)
    (h:Metric.ball c r⊆evalLemSet P t) (hfin:volume (evalLemSet P t)≠⊤) :
    Real.pi*r^2≤evalLemArea P t := by
  rw [←volume_ball_real c hr]
  exact ENNReal.toReal_mono hfin (measure_mono h)

#print axioms rootPolynomial_norm
#print axioms evalLemSet_disk_finite
#print axioms ball_area_lower
end KLR2025
