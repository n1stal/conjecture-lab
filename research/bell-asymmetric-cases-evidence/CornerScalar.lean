module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section
namespace GillBell

/-- Exact gain for two selected binary projectors rotated relative to the diagonal
strategy, on the state proportional to `|00〉 + ε |11〉`. A favorable sine sign
is chosen, and the original local-switch costs at `|00〉` are both zero. -/
noncomputable def cornerGain (d e c ε : ℝ) : ℝ :=
  -(ε^2*(d+e)/(1+ε^2))*(2*ε^2/(1+ε^2)) +
    c*(2*ε^2/(1+ε^2))^2 + |c| *(2*ε/(1+ε^2))^3

/-- A nonzero mixed coefficient admits an exact positive gain. -/
theorem cornerGain_pos (d e c : ℝ) (hd : 0 ≤ d) (he : 0 ≤ e) (hc : c ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 0 < cornerGain d e c ε := by
  let D : ℝ := d+e+2*|c|
  let ε : ℝ := |c|/(D+1)
  have ha : 0 < |c| := abs_pos.mpr hc
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hden : 0 < D+1 := by linarith
  have heps : 0 < ε := by dsimp [ε]; exact div_pos ha hden
  have heq : ε*(D+1) = |c| := by dsimp [ε]; field_simp
  have hprod : ε*D < |c| := by linarith
  have hle : ε ≤ 1 := by
    dsimp [ε]
    apply (div_le_iff₀ hden).2
    dsimp [D]; linarith
  have hsq : ε^2 ≤ 1 := by nlinarith
  have hnonneg : 0 ≤ ε*D := mul_nonneg heps.le hD
  have hbound : ε*D*(1+ε^2) < 2*|c| := by
    calc
      ε*D*(1+ε^2) ≤ ε*D*2 := mul_le_mul_of_nonneg_left (by linarith) hnonneg
      _ < 2*|c| := by linarith
  have hlow : -D ≤ -(d+e)+2*c := by
    dsimp [D]
    linarith [neg_abs_le c]
  have hterm : -ε*D*(1+ε^2) ≤ ε*(-(d+e)+2*c)*(1+ε^2) := by
    have h := mul_le_mul_of_nonneg_left hlow heps.le
    have h' := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 1+ε^2)
    linarith
  have hgood : 0 < 4*|c|+ε*(-(d+e)+2*c)*(1+ε^2) := by linarith
  refine ⟨ε,heps,hle,?_⟩
  have hid : cornerGain d e c ε =
      (2*ε^3*(4*|c|+ε*(-(d+e)+2*c)*(1+ε^2)))/(1+ε^2)^3 := by
    unfold cornerGain
    field_simp
    ring
  rw [hid]
  positivity

#print axioms cornerGain_pos
end GillBell
