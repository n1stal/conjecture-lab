module
public import TailBase
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace Erdos1968Tail
open scoped Classical

/-- The mesh cutoff has an O(1) additive logarithmic slack, compensating
the inverse-scale boundary loss and the O(t⁻²) mesh factors. -/
theorem scaleCutoff_parameters {C₀ t:ℝ} (hC:0<C₀)
    (ht : max 4 (16*C₀+9)≤t) :
    let D:=16*C₀+8
    let Δ:ℝ:=(t^2)⁻¹
    let j:=Nat.ceil ((t+D)/Δ)
    let L:=scaleL Δ j
    let a:=L/(scaleR Δ*t*(1+Δ))
    0<Δ ∧ Δ≤1 ∧ 0<j ∧ t+D≤L ∧ L<t+D+Δ ∧
      1≤a ∧ a≤2 ∧ 1+4*C₀/L+2/t≤a := by
  dsimp only
  let D:=16*C₀+8
  let Δ:ℝ:=(t^2)⁻¹
  let j:=Nat.ceil ((t+D)/Δ)
  let L:=scaleL Δ j
  let den:=scaleR Δ*t*(1+Δ)
  let a:=L/den
  change 0<Δ ∧ Δ≤1 ∧ 0<j ∧ t+D≤L ∧ L<t+D+Δ ∧
    1≤a ∧ a≤2 ∧ 1+4*C₀/L+2/t≤a
  have ht4 : 4≤t := (le_max_left _ _).trans ht
  have htD : D+1≤t := by
    dsimp [D]
    have h := (le_max_right 4 (16*C₀+9)).trans ht
    linarith
  have htpos : 0<t := by linarith
  have hD : 0<D := by dsimp [D]; linarith
  have hΔ : 0<Δ := by dsimp [Δ]; positivity
  have hΔh : Δ≤1/2 := by
    dsimp [Δ]
    rw [inv_eq_one_div]
    apply (div_le_iff₀ (by positivity : 0<t^2)).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr ht4) (show 0≤t+4 by linarith)]
  have hΔ1 : Δ≤1 := hΔh.trans (by norm_num)
  have hq : 0<(t+D)/Δ := div_pos (by linarith) hΔ
  have hjcast : (t+D)/Δ≤(j:ℝ) := Nat.le_ceil _
  have hjcast2 : (j:ℝ)<(t+D)/Δ+1 := Nat.ceil_lt_add_one hq.le
  have hj : 0<j := by
    by_contra! hh
    have he : j=0 := Nat.eq_zero_of_le_zero hh
    simp only [he,Nat.cast_zero] at hjcast
    linarith
  have hLlo : t+D≤L := by
    change t+D≤(j:ℝ)*Δ
    exact (div_le_iff₀ hΔ).mp hjcast
  have hLhi : L<t+D+Δ := by
    have hh := mul_lt_mul_of_pos_right hjcast2 hΔ
    have he : ((t+D)/Δ+1)*Δ=t+D+Δ := by field_simp [hΔ.ne'] <;> ring
    rw [he] at hh
    exact hh
  have hLpos : 0<L := by linarith
  have hExp : scaleR Δ≤1+2*Δ := by
    unfold scaleR
    have hb := Real.exp_bound_div_one_sub_of_interval hΔ.le (by linarith)
    apply hb.trans
    rw [div_le_iff₀ (show 0<1-Δ by linarith)]
    have hm := mul_nonneg hΔ.le (show 0≤1-2*Δ by linarith)
    nlinarith
  have hExp1 : 1≤scaleR Δ := by
    unfold scaleR
    simpa using Real.exp_le_exp.mpr hΔ.le
  have hmesh : scaleR Δ*(1+Δ) ≤ 1+4*Δ := by
    have hm := mul_le_mul_of_nonneg_right hExp (show 0≤1+Δ by linarith)
    have hn := mul_nonneg hΔ.le (show 0≤1-2*Δ by linarith)
    nlinarith
  have hmesh1 : 1≤scaleR Δ*(1+Δ) := by
    calc
      1=1*1 := by ring
      _ ≤ scaleR Δ*(1+Δ) :=
        mul_le_mul hExp1 (by linarith) zero_le_one (by linarith)
  have hdenpos : 0<den := by unfold den scaleR; positivity
  have hdenlo : t≤den := by
    have hm := mul_le_mul_of_nonneg_right hmesh1 htpos.le
    dsimp [den]
    nlinarith only [hm]
  have hdenhi : den≤t+1 := by
    have hm := mul_le_mul_of_nonneg_right hmesh htpos.le
    have hmul : t*Δ=1/t := by dsimp [Δ]; field_simp [htpos.ne'] <;> ring
    have hh : 4/t≤1 := (div_le_iff₀ htpos).mpr (by linarith)
    calc
      den = scaleR Δ*(1+Δ)*t := by dsimp [den]; ring
      _ ≤ (1+4*Δ)*t := hm
      _ = t+4*(t*Δ) := by ring
      _ = t+4/t := by rw [hmul] <;> ring
      _ ≤ t+1 := by linarith only [hh]
  have hden2 : den≤2*t := by linarith
  have ha2 : a≤2 := by
    dsimp [a]
    apply (div_le_iff₀ hdenpos).mpr
    linarith
  have hDa : (D-1)/(2*t)≤a-1 := by
    calc
      _ ≤ (D-1)/den :=
        div_le_div_of_nonneg_left (by dsimp [D]; linarith) hdenpos hden2
      _ ≤ (L-den)/den :=
        div_le_div_of_nonneg_right (by linarith) hdenpos.le
      _=a-1 := by dsimp [a]; field_simp [hdenpos.ne'] <;> ring
  have hCdiv : 4*C₀/L≤4*C₀/t :=
    div_le_div_of_nonneg_left (by positivity) htpos (by linarith)
  have hmargin : 4*C₀/t+2/t≤(D-1)/(2*t) := by
    have he : 4*C₀/t+2/t=(8*C₀+4)/(2*t) := by field_simp [htpos.ne'] <;> ring
    rw [he]
    apply div_le_div_of_nonneg_right _ (by positivity)
    dsimp [D]
    linarith
  have haLower : 1+4*C₀/L+2/t≤a := by linarith
  have ha1 : 1≤a := by
    have h1 : 0≤4*C₀/L := by positivity
    have h2 : 0≤2/t := by positivity
    linarith
  exact ⟨hΔ,hΔ1,hj,hLlo,hLhi,ha1,ha2,haLower⟩

end Erdos1968Tail
