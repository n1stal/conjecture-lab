module
public import IntervalBase
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section
namespace GhRaInterval2026
open MeasureTheory Set Metric
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 300000

/-- The area of the literal open rectangle in the complex plane. -/
lemma interval_rectangle_volume (H:ℝ) :
    volume ({z:ℂ | |z.re|<3 ∧ |z.im|<H}:Set ℂ)=ENNReal.ofReal (12*H) := by
  let S : Set (ℝ×ℝ) := Set.Ioo (-3:ℝ) 3 ×ˢ Set.Ioo (-H) H
  have hS : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Ioo
  have he : ({z:ℂ | |z.re|<3 ∧ |z.im|<H}:Set ℂ)=
      Complex.measurableEquivRealProd ⁻¹' S := by
    ext z
    simp [S,abs_lt]
  rw [he,Complex.volume_preserving_equiv_real_prod.measure_preimage hS.nullMeasurableSet]
  unfold S
  rw [MeasureTheory.Measure.volume_eq_prod,MeasureTheory.Measure.prod_prod,
    Real.volume_Ioo,Real.volume_Ioo,←ENNReal.ofReal_mul (by norm_num : 0≤(3:ℝ)-(-3))]
  congr 1
  ring

lemma interval_disk_volume_real (z:ℂ) {R:ℝ}(hR:0≤R) :
    (volume (Metric.ball z R)).toReal=Real.pi*R^2:=by
  rw [Complex.volume_ball,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hR]
  simp [mul_comm]

/-- Actual Lebesgue-area bound for the endpoint disk and the narrow
central strip, with no measurability assumption on a surrogate cover. -/
theorem interval_cover_area {P:Polynomial ℂ}{R H:ℝ}
    (hR:0≤R)(hH:0≤H)
    (hcover:unitSet P⊆Metric.ball (-2:ℂ) R ∪
      {z:ℂ | |z.re|<3 ∧ |z.im|<H}) :
    unitArea P≤Real.pi*R^2+12*H:=by
  let B:=Metric.ball (-2:ℂ) R
  let S:Set ℂ:={z | |z.re|<3 ∧ |z.im|<H}
  have hB:volume B≠⊤:=measure_ball_lt_top.ne
  have hS:volume S≠⊤:=by
    dsimp [S]
    rw [interval_rectangle_volume]
    exact ENNReal.ofReal_ne_top
  have hfin:volume B+volume S≠⊤:=ENNReal.add_ne_top.mpr ⟨hB,hS⟩
  have hle:volume (unitSet P)≤volume B+volume S:=
    (measure_mono hcover).trans (measure_union_le B S)
  unfold unitArea
  calc
    _≤(volume B+volume S).toReal:=ENNReal.toReal_mono hfin hle
    _=(volume B).toReal+(volume S).toReal:=ENNReal.toReal_add hB hS
    _=Real.pi*R^2+12*H:=by
      dsimp [B,S]
      rw [interval_disk_volume_real _ hR,interval_rectangle_volume,
        ENNReal.toReal_ofReal (by positivity : 0≤12*H)]

#print axioms interval_cover_area
end
end GhRaInterval2026
