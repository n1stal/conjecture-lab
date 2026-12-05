module
public import TailBase
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace Erdos1968Tail
open Set Filter Finset Polynomial MeasureTheory Erdos1991Cesaro
open scoped Classical ENNReal Topology Polynomial

/-- Measurability of the actual strict superlevel set, not an angular proxy. -/
theorem tailSet_measurable (A : ℝ) (p : ℝ[X]) :
    MeasurableSet {x : ℝ | x ∈ Set.Icc (-1:ℝ) 1 ∧ A < |p.eval x|} := by
  exact measurableSet_Icc.inter (measurableSet_lt measurable_const (continuous_abs.comp p.continuous).measurable)

theorem tailMeasure_nonneg (A : ℝ) (p : ℝ[X]) : 0 ≤ tailMeasure A p := measureReal_nonneg

theorem tailMeasure_le_two (A : ℝ) (p : ℝ[X]) : tailMeasure A p ≤ 2 := by
  unfold tailMeasure
  have h : volume.real (Set.Icc (-1:ℝ) 1) = 2 := by
    rw [measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  rw [← h]
  exact measureReal_mono (fun x hx => hx.1) isCompact_Icc.measure_ne_top

theorem rowTail_values_nonempty {n:ℕ} (hn:0<n) (R:Row n) (A:ℝ) :
    ({v : ℝ | ∃ p : ℝ[X], admissibleTail R p ∧ v = tailMeasure A p} : Set ℝ).Nonempty := by
  refine ⟨tailMeasure A 0,0,?_,rfl⟩
  constructor
  · simpa using hn
  · intro i
    simp

theorem rowTail_values_bddAbove {n:ℕ} (R:Row n) (A:ℝ) :
    BddAbove {v : ℝ | ∃ p : ℝ[X], admissibleTail R p ∧ v = tailMeasure A p} := by
  refine ⟨2,?_⟩
  rintro v ⟨p,hp,rfl⟩
  exact tailMeasure_le_two _ _

theorem tailMeasure_le_rowTail {n:ℕ} {R:Row n} {p:ℝ[X]} {A:ℝ}
    (hp:admissibleTail R p) : tailMeasure A p ≤ rowTail R A :=
  le_csSup (rowTail_values_bddAbove R A) ⟨p,hp,rfl⟩

theorem rowTail_le_of_bound {n:ℕ} (hn:0<n) (R:Row n) (A v:ℝ)
    (h : ∀ p : ℝ[X], admissibleTail R p → tailMeasure A p ≤ v) : rowTail R A ≤ v := by
  apply csSup_le (rowTail_values_nonempty hn R A)
  rintro u ⟨p,hp,rfl⟩
  exact h p hp

theorem rowTail_nonneg {n:ℕ} (hn:0<n) (R:Row n) (A:ℝ) : 0≤rowTail R A := by
  obtain ⟨v,hv⟩ := rowTail_values_nonempty hn R A
  obtain ⟨p,hp,rfl⟩ := hv
  exact (tailMeasure_nonneg A p).trans (tailMeasure_le_rowTail hp)

theorem rowTail_le_two {n:ℕ} (hn:0<n) (R:Row n) (A:ℝ) : rowTail R A ≤ 2 :=
  rowTail_le_of_bound hn R A 2 (fun p _ => tailMeasure_le_two A p)

theorem lowerEnvelope_nonempty (n:ℕ) (A:ℝ) :
    (Set.range fun R:Row n => rowTail R A).Nonempty := ⟨_,chebRow n,rfl⟩

theorem lowerEnvelope_values_bddBelow {n:ℕ} (hn:0<n) (A:ℝ) :
    BddBelow (Set.range fun R:Row n => rowTail R A) := by
  refine ⟨0,?_⟩
  rintro v ⟨R,rfl⟩
  exact rowTail_nonneg hn R A

theorem lowerEnvelope_le_rowTail {n:ℕ} (hn:0<n) (R:Row n) (A:ℝ) :
    lowerEnvelope n A ≤ rowTail R A :=
  csInf_le (lowerEnvelope_values_bddBelow hn A) ⟨R,rfl⟩

theorem lowerEnvelope_ge_of_bound {n:ℕ} (A v:ℝ)
    (h : ∀ R:Row n, v≤rowTail R A) : v≤lowerEnvelope n A := by
  apply le_csInf (lowerEnvelope_nonempty n A)
  rintro u ⟨R,rfl⟩
  exact h R

theorem lowerEnvelope_nonneg {n:ℕ} (hn:0<n) (A:ℝ) : 0≤lowerEnvelope n A :=
  lowerEnvelope_ge_of_bound A 0 (fun R=>rowTail_nonneg hn R A)

theorem lowerEnvelope_le_two {n:ℕ} (hn:0<n) (A:ℝ) : lowerEnvelope n A ≤ 2 :=
  (lowerEnvelope_le_rowTail hn (chebRow n) A).trans (rowTail_le_two hn (chebRow n) A)

theorem envelope_eventually_bounds (A:ℝ) :
    ∀ᶠ n:ℕ in atTop, 0≤lowerEnvelope n A ∧ lowerEnvelope n A≤2 := by
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  exact ⟨lowerEnvelope_nonneg (by omega) A,lowerEnvelope_le_two (by omega) A⟩

/-- The universal row lower bound passes to the actual eventual envelope. -/
theorem le_E_of_eventually_le {A v:ℝ}
    (h:∀ᶠ n:ℕ in atTop, ∀ R:Row n,v≤rowTail R A) : v≤E A := by
  unfold E
  have hb : (atTop:Filter ℕ).IsBoundedUnder (· ≤ ·) (fun n=>lowerEnvelope n A) :=
    ⟨2,(envelope_eventually_bounds A).mono fun _ hx=>hx.2⟩
  apply le_liminf_of_le hb.isCoboundedUnder_flip
  exact h.mono fun n hn=>lowerEnvelope_ge_of_bound A v hn

/-- One explicit row per sufficiently large n bounds the same envelope above. -/
theorem E_le_of_eventually_le {A v:ℝ}
    (h:∀ᶠ n:ℕ in atTop, ∃ R:Row n,rowTail R A≤v) : E A≤v := by
  have h' : ∀ᶠ n:ℕ in atTop, lowerEnvelope n A≤v := by
    filter_upwards [h,eventually_ge_atTop (1:ℕ)] with n hx hn
    obtain ⟨R,hR⟩:=hx
    exact (lowerEnvelope_le_rowTail (by omega) R A).trans hR
  unfold E
  apply liminf_le_of_le (show (atTop:Filter ℕ).IsBoundedUnder (· ≥ ·) (fun n=>lowerEnvelope n A) from
    ⟨0,(envelope_eventually_bounds A).mono fun _ hx=>hx.1⟩)
  intro b hb
  obtain ⟨n,h₁,h₂⟩ := (hb.and h').exists
  exact h₁.trans h₂

/-- For every strictly smaller target, the supremum guarantees one single
actual polynomial on every row, with a threshold independent of the row. -/
theorem exists_actual_polynomial_of_lt_eventual_row {A v:ℝ}
    (h:∀ᶠ n:ℕ in atTop, ∀ R:Row n,v<rowTail R A) :
    ∀ᶠ n:ℕ in atTop, ∀ R:Row n, ∃ p:ℝ[X], admissibleTail R p ∧ v<tailMeasure A p := by
  filter_upwards [h,eventually_ge_atTop (1:ℕ)] with n hn hp R
  by_contra! hnone
  have hle:=rowTail_le_of_bound (by omega : 0<n) R A v hnone
  exact (not_lt_of_ge hle) (hn R)

/-- The liminf definition of E is exactly the supremum of all eventual
strict-measure constants for one single admissible polynomial on every
row. This identifies the historical extremal quantifier literally. -/
theorem E_eq_sup_eventual_polynomials (A:ℝ) :
    E A = sSup {v:ℝ | ∀ᶠ n:ℕ in atTop,∀ R:Row n,
      ∃ p:ℝ[X],admissibleTail R p ∧ v<tailMeasure A p} := by
  let S : Set ℝ := {v:ℝ | ∀ᶠ n:ℕ in atTop,∀ R:Row n,
      ∃ p:ℝ[X],admissibleTail R p ∧ v<tailMeasure A p}
  have hSne : S.Nonempty := by
    refine ⟨-1,?_⟩
    change ∀ᶠ n:ℕ in atTop,∀ R:Row n,∃p:ℝ[X],admissibleTail R p ∧ -1<tailMeasure A p
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn R
    refine ⟨0,⟨?_,?_⟩,?_⟩
    · simpa using (show 0<n by omega)
    · intro i; simp
    · linarith [tailMeasure_nonneg A 0]
  have hSbd : BddAbove S := by
    refine ⟨2,?_⟩
    intro v hv
    change ∀ᶠ n:ℕ in atTop,∀ R:Row n,∃p:ℝ[X],admissibleTail R p ∧ v<tailMeasure A p at hv
    obtain ⟨n,hn⟩:=hv.exists
    obtain ⟨p,hp,hp'⟩:=hn (chebRow n)
    exact (hp'.trans_le (tailMeasure_le_two A p)).le
  change E A=sSup S
  apply le_antisymm
  · by_contra! hbad
    let v:ℝ:=(E A+sSup S)/2
    have hv₁:sSup S<v:=by dsimp [v]; linarith
    have hv₂:v<E A:=by dsimp [v]; linarith
    have hb : (atTop:Filter ℕ).IsBoundedUnder (· ≥ ·) (fun n=>lowerEnvelope n A) :=
      ⟨0,(envelope_eventually_bounds A).mono fun _ hx=>hx.1⟩
    have hev:=eventually_lt_of_lt_liminf (show v<Filter.liminf (fun n:ℕ=>lowerEnvelope n A) atTop from hv₂) hb
    have hmem : v∈S := by
      apply exists_actual_polynomial_of_lt_eventual_row
      filter_upwards [hev,eventually_ge_atTop (1:ℕ)] with n hn hn' R
      exact hn.trans_le (lowerEnvelope_le_rowTail (by omega) R A)
    exact (not_le_of_gt hv₁) (le_csSup hSbd hmem)
  · apply csSup_le hSne
    intro v hv
    change ∀ᶠ n:ℕ in atTop,∀ R:Row n,∃p:ℝ[X],admissibleTail R p ∧ v<tailMeasure A p at hv
    apply le_E_of_eventually_le
    filter_upwards [hv] with n hn R
    obtain ⟨p,hp,hv'⟩:=hn R
    exact (hv'.trans_le (tailMeasure_le_rowTail hp)).le

end Erdos1968Tail
