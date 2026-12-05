module
public import FixedChebKernelBase
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Convert
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases

@[expose] public section
noncomputable section
namespace Erdos1991Cesaro.FixedCheb
open Set MeasureTheory Filter
open scoped BigOperators

/-- The coefficients are frozen at s before using integer-frequency orthogonality. -/
def frozenPrefix (N m : ℕ) (H : ℕ → ℝ → ℝ) (s t : ℝ) : ℝ :=
  pref N m (fun n => Real.cos ((n:ℝ)*t) * H n s)

private theorem integral_cos_integer (q : ℤ) (hq : q ≠ 0) :
    (∫ x in (0:ℝ)..2*Real.pi, Real.cos ((q:ℝ)*x)) = 0 := by
  have hq' : (q:ℝ) ≠ 0 := by exact_mod_cast hq
  rw [intervalIntegral.integral_comp_mul_left Real.cos hq']
  have hsin : Real.sin ((q:ℝ)*(2*Real.pi)) = 0 := by
    have h := Real.sin_int_mul_pi (q*2)
    push_cast at h
    convert h using 2 <;> ring
  simp [integral_cos, hsin]

/-- Full-circle orthogonality of positive integer cosine frequencies. -/
theorem integral_cos_pair (i j : ℕ) (hi : 0 < i) (hj : 0 < j) :
    (∫ t in (0:ℝ)..2*Real.pi, Real.cos ((i:ℝ)*t) * Real.cos ((j:ℝ)*t)) =
      if i=j then Real.pi else 0 := by
  let a : ℤ := (i:ℤ)+(j:ℤ)
  let b : ℤ := (i:ℤ)-(j:ℤ)
  have ha : a ≠ 0 := by dsimp [a]; omega
  have hprod : ∀ t : ℝ,
      Real.cos ((i:ℝ)*t) * Real.cos ((j:ℝ)*t) =
        (1/2:ℝ)*(Real.cos ((a:ℝ)*t)+Real.cos ((b:ℝ)*t)) := by
    intro t
    have heqA : (a:ℝ)*t = (i:ℝ)*t+(j:ℝ)*t := by
      simp [a]; ring
    have heqB : (b:ℝ)*t = (i:ℝ)*t-(j:ℝ)*t := by
      simp [b]; ring
    rw [heqA, heqB, Real.cos_add, Real.cos_sub]
    ring
  simp_rw [hprod, intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  rw [integral_cos_integer a ha]
  by_cases h : i=j
  · subst j
    have hb : b = 0 := by simp [b]
    simp [hb, Real.cos_zero, intervalIntegral.integral_const] <;> ring
  · have hb : b ≠ 0 := by dsimp [b]; omega
    rw [integral_cos_integer b hb]
    simp [h]

/-- Parseval for the finite signed cosine sums used in frozen shells. -/
theorem integral_frozen_square (N m : ℕ) (hN : 0 < N) (c : ℕ → ℝ) :
    (∫ t in (0:ℝ)..2*Real.pi,
       (∑ i ∈ Finset.range m, c i * Real.cos (((N+i:ℕ):ℝ)*t))^2) =
    Real.pi * ∑ i ∈ Finset.range m, (c i)^2 := by
  classical
  have hsq : ∀ t : ℝ,
      (∑ i ∈ Finset.range m, c i * Real.cos (((N+i:ℕ):ℝ)*t))^2 =
      ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
        (c i*c j)*(Real.cos (((N+i:ℕ):ℝ)*t)*Real.cos (((N+j:ℕ):ℝ)*t)) := by
    intro t
    rw [pow_two, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  simp_rw [hsq]
  have hint : ∀ i j : ℕ,
      IntervalIntegrable (fun t : ℝ =>
        (c i*c j)*(Real.cos (((N+i:ℕ):ℝ)*t)*Real.cos (((N+j:ℕ):ℝ)*t)))
        volume 0 (2*Real.pi) := fun i j =>
          Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_finsetSum
     (fun i _ => Continuous.intervalIntegrable
       (continuous_finsetSum _ (fun j _ => by fun_prop)) _ _)]
  calc
    (∑ i ∈ Finset.range m, ∫ t in (0:ℝ)..2*Real.pi, ∑ j ∈ Finset.range m,
        (c i*c j)*(Real.cos (((N+i:ℕ):ℝ)*t)*Real.cos (((N+j:ℕ):ℝ)*t))) =
        ∑ i ∈ Finset.range m, Real.pi*(c i)^2 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [intervalIntegral.integral_finsetSum (fun j _ => hint i j)]
      have hpair : ∀ j : ℕ,
          (∫ t in (0:ℝ)..2*Real.pi,
            Real.cos (((N+i:ℕ):ℝ)*t)*Real.cos (((N+j:ℕ):ℝ)*t)) =
              if N+i=N+j then Real.pi else 0 :=
        fun j => integral_cos_pair (N+i) (N+j) (by omega) (by omega)
      simp_rw [intervalIntegral.integral_const_mul, hpair]
      have hdiag : ∀ j : ℕ,
          c i*c j*(if N+i=N+j then Real.pi else 0) =
            if j=i then Real.pi*(c i)^2 else 0 := by
        intro j
        by_cases hj : j=i
        · subst j; simp <;> ring
        · have hne : N+i ≠ N+j := by omega
          simp [hne, hj, Ne.symm hj]
      simp_rw [hdiag]
      simp [hi]
    _ = _ := by rw [Finset.mul_sum]

theorem integral_frozenPrefix_sq (N m : ℕ) (hN : 0 < N) (H : ℕ → ℝ → ℝ)
    (s : ℝ) :
    (∫ t in (0:ℝ)..2*Real.pi, (frozenPrefix N m H s t)^2) =
    Real.pi / (N:ℝ)^2 * ∑ i ∈ Finset.range m, (H (N+i) s)^2 := by
  have hsum : ∀ t : ℝ, (frozenPrefix N m H s t)^2 =
      (1/(N:ℝ)^2)*(∑ i ∈ Finset.range m, H (N+i) s * Real.cos (((N+i:ℕ):ℝ)*t))^2 := by
    intro t
    simp only [frozenPrefix, pref]
    rw [div_pow]
    have h := Finset.sum_congr (s₁:=Finset.range m) rfl
      (fun i _ => mul_comm (Real.cos (((N+i:ℕ):ℝ)*t)) (H (N+i) s))
    rw [h]
    ring
  simp_rw [hsum, intervalIntegral.integral_const_mul, integral_frozen_square N m hN]
  ring

theorem integral_frozenPrefix_le (N m : ℕ) (hN : 0 < N) (hm : m≤N)
    (H : ℕ → ℝ → ℝ) (s C : ℝ) (hC : 0≤C)
    (hH : ∀ n, N≤n → n<2*N → |H n s|≤C) :
    (∫ t in (0:ℝ)..2*Real.pi, (frozenPrefix N m H s t)^2) ≤
    Real.pi*C^2/(N:ℝ) := by
  rw [integral_frozenPrefix_sq N m hN]
  have hN' : (0:ℝ)<N := by exact_mod_cast hN
  have hh : ∀ i ∈ Finset.range m, (H (N+i) s)^2 ≤ C^2 := by
    intro i hi
    have hii := Finset.mem_range.mp hi
    have hbound := hH (N+i) (by omega) (by omega)
    nlinarith [abs_nonneg (H (N+i) s), sq_abs (H (N+i) s),
      mul_nonneg (sub_nonneg.mpr hbound) (add_nonneg hC (abs_nonneg (H (N+i) s)))]
  have hs : ∑ i ∈ Finset.range m, (H (N+i) s)^2 ≤ (N:ℝ)*C^2 := calc
    _ ≤ ∑ _i ∈ Finset.range m, C^2 := Finset.sum_le_sum hh
    _ = (m:ℝ)*C^2 := by simp
    _ ≤ (N:ℝ)*C^2 := by gcongr
  calc
    _ ≤ Real.pi/(N:ℝ)^2*((N:ℝ)*C^2) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by field_simp <;> ring

/-- Markov applied to one fixed frozen endpoint, with no moving
coefficients in the orthogonality calculation. -/
theorem frozen_bad_measure (N m : ℕ) (hN : 0<N) (hm : m≤N)
    (H : ℕ → ℝ → ℝ) (s C γ : ℝ) (hC : 0≤C) (hγ : 0<γ)
    (hH : ∀ n, N≤n → n<2*N → |H n s|≤C) :
    (volume : Measure ℝ).real {t | t ∈ Icc 0 (2*Real.pi) ∧
      γ < |frozenPrefix N m H s t|} ≤ Real.pi*C^2/((N:ℝ)*γ^2) := by
  let μ : Measure ℝ := volume.restrict (Icc 0 (2*Real.pi))
  let g : ℝ → ℝ := fun t => (frozenPrefix N m H s t)^2
  have hcont : Continuous g := by
    unfold g frozenPrefix pref
    fun_prop
  have hg : Integrable g μ := hcont.integrableOn_Icc
  have hMark := mul_meas_ge_le_integral_of_nonneg
    (μ:=μ) (f:=g) (Eventually.of_forall fun t => sq_nonneg (frozenPrefix N m H s t))
    hg (γ^2)
  have hgmeas : MeasurableSet {x | γ^2 ≤ g x} :=
    measurableSet_le measurable_const hcont.measurable
  rw [measureReal_restrict_apply hgmeas] at hMark
  have hsubset : {t : ℝ | t ∈ Icc 0 (2*Real.pi) ∧ γ < |frozenPrefix N m H s t|} ⊆
      ({x | γ^2 ≤ g x} ∩ Icc 0 (2*Real.pi)) := by
    intro t ht
    refine ⟨?_, ht.1⟩
    dsimp [g]
    have Habs := ht.2
    nlinarith [sq_abs (frozenPrefix N m H s t),
      mul_pos (sub_pos.mpr Habs)
       (show 0<γ+|frozenPrefix N m H s t| by positivity)]
  have hvol : volume ({x | γ^2 ≤ g x} ∩ Icc 0 (2*Real.pi)) ≠ ⊤ :=
    measure_ne_top_of_subset inter_subset_right isCompact_Icc.measure_ne_top
  have hmono := measureReal_mono (μ:=volume) hsubset hvol
  have hle := mul_le_mul_of_nonneg_left hmono (sq_nonneg γ)
  have hInt : (∫ t, g t ∂μ) = ∫ t in (0:ℝ)..2*Real.pi, g t := by
    rw [intervalIntegral.integral_of_le (by positivity), ← integral_Icc_eq_integral_Ioc] <;> rfl
  rw [hInt] at hMark
  have hL2 := integral_frozenPrefix_le N m hN hm H s C hC hH
  change (∫ t in (0:ℝ)..2*Real.pi, g t) ≤ _ at hL2
  have hfinal := hle.trans (hMark.trans hL2)
  have hp : 0<γ^2 := by positivity
  apply (le_div_iff₀ (mul_pos (by exact_mod_cast hN) hp)).2
  have hN' : (0:ℝ)<N := by exact_mod_cast hN
  have hh := (le_div_iff₀ hN').1 hfinal
  linarith [show (volume : Measure ℝ).real
      {t | t ∈ Icc 0 (2*Real.pi) ∧ γ < |frozenPrefix N m H s t|} *
      ((N:ℝ)*γ^2) =
      γ^2*(volume : Measure ℝ).real
      {t | t ∈ Icc 0 (2*Real.pi) ∧ γ < |frozenPrefix N m H s t|} * (N:ℝ) by ring]

end Erdos1991Cesaro.FixedCheb
