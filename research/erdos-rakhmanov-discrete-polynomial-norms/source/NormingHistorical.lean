module
public import NormingActual
public import NormingExactDegree
public import Mathlib.Order.Filter.AtTopBot.Archimedean
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section
noncomputable section
namespace ErdosDiscreteNorm
open Polynomial Set Filter
open scoped Topology

/-- The explicit near-critical logarithmic gain in the oversampled case. -/
def oversamplingGain (N D : ℕ) : ℝ :=
  (1+Real.log ((N:ℝ)/((N-D:ℕ):ℝ)))/200

theorem oversamplingGain_nonneg {N D : ℕ} (h : D < N) :
    0 ≤ oversamplingGain N D := by
  have hpos : (0:ℝ) < ((N-D:ℕ):ℝ) := by exact_mod_cast (show 0 < N-D by omega)
  have hle : ((N-D:ℕ):ℝ) ≤ (N:ℝ) := by exact_mod_cast Nat.sub_le N D
  have harg : 1 ≤ (N:ℝ)/((N-D:ℕ):ℝ) := by
    apply (le_div_iff₀ hpos).2
    simp
  have hlog := Real.log_nonneg harg
  dsimp [oversamplingGain]
  linarith

/-- One actual degree-D polynomial and point for every oversampled row,
with exact degree rather than only the degree cutoff. -/
theorem oversampled_exact_degree {N D : ℕ} (hND : D < N)
    (nodes : Fin N → ℝ) (hnode : Function.Injective nodes)
    (hmem : ∀ i, nodes i ∈ Set.Icc (-1) 1) :
    ∃ P : Polynomial ℝ, P.degree = (D:WithBot ℕ) ∧
      (∀ i, |P.eval (nodes i)| ≤ 1) ∧
      ∃ x ∈ Set.Icc (-1:ℝ) 1, oversamplingGain N D < |P.eval x| := by
  obtain ⟨P,hP,hs,x,hx,ht⟩ := rakhmanov2007_interval_lower hND nodes hnode hmem
  obtain ⟨Q,hQ,hQs,hQt⟩ := exact_degree_strict_witness nodes hmem
    (oversamplingGain_nonneg hND) hx P hP hs ht
  exact ⟨Q,hQ,hQs,x,hx,hQt⟩

/-- An explicit rate also defined for rows with no oversampling. The rate
depends only on the integer row sizes, never on the node positions. -/
def nearCriticalRate (m : ℕ → ℕ) (n : ℕ) : ℝ :=
  if n < m n then oversamplingGain (m n) n else (n:ℝ)

theorem nearCriticalRate_tendsto (m : ℕ → ℕ)
    (hm : Tendsto (fun n : ℕ => (m n:ℝ)/(n:ℝ)) atTop (𝓝 1)) :
    Tendsto (nearCriticalRate m) atTop atTop := by
  apply tendsto_atTop.2
  intro A
  let R := Real.exp (200*A)
  have hR : 0 < R := Real.exp_pos _
  have hR1 : (1:ℝ) < 1+R⁻¹ := by exact lt_add_of_pos_right _ (inv_pos.mpr hR)
  have hr : ∀ᶠ n : ℕ in atTop, (m n:ℝ)/(n:ℝ) < 1+R⁻¹ :=
    hm.eventually (Iio_mem_nhds hR1)
  have hlarge : ∀ᶠ n : ℕ in atTop, A ≤ (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop A)
  filter_upwards [hr,hlarge,eventually_ge_atTop (1:ℕ)] with n hratio hnA hn
  by_cases hnm : n < m n
  · rw [nearCriticalRate,ite_eq_left hnm]
    have hnpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hmpos : (0:ℝ) < ((m n-n:ℕ):ℝ) := by
      exact_mod_cast (show 0 < m n-n by omega)
    have h' := (div_lt_iff₀ hnpos).mp hratio
    have hdiff : (m n:ℝ)-(n:ℝ) < R⁻¹*(n:ℝ) := by nlinarith
    have hmul := mul_lt_mul_of_pos_left hdiff hR
    rw [← mul_assoc,mul_inv_cancel₀ hR.ne',one_mul] at hmul
    have hnle : (n:ℝ) ≤ (m n:ℝ) := by exact_mod_cast hnm.le
    have harg : R < (m n:ℝ)/((m n-n:ℕ):ℝ) := by
      apply (lt_div_iff₀ hmpos).2
      rw [Nat.cast_sub hnm.le]
      exact hmul.trans_le hnle
    have hlog := Real.log_lt_log hR harg
    dsimp [R] at hlog
    rw [Real.log_exp] at hlog
    dsimp [oversamplingGain]
    linarith
  · rw [nearCriticalRate,ite_eq_right hnm]
    exact hnA

/-- Literal 1991 p.259 near-critical question: given every row-size
sequence m(n) with m(n)/n tending to 1, there is a diverging rate depending
only on row size. For every n and every distinct actual row of that size,
one exact-degree-n real polynomial obeys sampled unit bounds yet exceeds
that rate at an actual interval point. Undersampling is included. -/
theorem erdos1991_p259_near_critical (m : ℕ → ℕ)
    (hm : Tendsto (fun n : ℕ => (m n:ℝ)/(n:ℝ)) atTop (𝓝 1)) :
    ∃ f : ℕ → ℝ, Tendsto f atTop atTop ∧
      ∀ n : ℕ, ∀ nodes : Fin (m n) → ℝ, Function.Injective nodes →
        (∀ i, nodes i ∈ Set.Icc (-1) 1) →
        ∃ P : Polynomial ℝ, P.degree = (n:WithBot ℕ) ∧
          (∀ i, |P.eval (nodes i)| ≤ 1) ∧
          ∃ x ∈ Set.Icc (-1:ℝ) 1, f n < |P.eval x| := by
  refine ⟨nearCriticalRate m,nearCriticalRate_tendsto m hm,?_⟩
  intro n nodes hnode hmem
  by_cases hnm : n < m n
  · simpa only [nearCriticalRate,ite_eq_left hnm] using
      oversampled_exact_degree hnm nodes hnode hmem
  · have hle : m n ≤ n := le_of_not_gt hnm
    obtain ⟨P,hP,hs,x,hx,ht⟩ := undersampled_exact_degree hle nodes
      (Nat.cast_nonneg n)
    refine ⟨P,hP,?_,x,hx,?_⟩
    · intro i
      simp [hs i]
    · simpa only [nearCriticalRate,ite_eq_right hnm] using ht

/-- Fixed positive oversampling tolerance, uniformly over all smaller row
sizes as well (stronger than the 1967 statement for one floor). -/
theorem erdos1967_oversampling_uniform (A : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ n m : ℕ, 0 < n → (m:ℝ) ≤ (1+ε)*(n:ℝ) →
        ∀ nodes : Fin m → ℝ, Function.Injective nodes →
          (∀ i, nodes i ∈ Set.Icc (-1) 1) →
          ∃ P : Polynomial ℝ, P.degree = (n:WithBot ℕ) ∧
            (∀ i, |P.eval (nodes i)| ≤ 1) ∧
            ∃ x ∈ Set.Icc (-1:ℝ) 1, A < |P.eval x| := by
  let A' := max A 0
  let R := Real.exp (200*A'+1)
  let ε := Real.exp (-(200*A'+1))
  have hA' : 0 ≤ A' := le_max_right _ _
  have hAA' : A ≤ A' := le_max_left _ _
  have hR : 0 < R := Real.exp_pos _
  have hε : 0 < ε := Real.exp_pos _
  have hprod : R*ε = 1 := by
    dsimp [R,ε]
    rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  refine ⟨ε,hε,?_⟩
  intro n m hn hm nodes hnode hmem
  by_cases hnm : n < m
  · have hmpos : (0:ℝ) < ((m-n:ℕ):ℝ) := by
      exact_mod_cast (show 0 < m-n by omega)
    have hdiff : (m:ℝ)-(n:ℝ) ≤ ε*(n:ℝ) := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hdiff hR.le
    rw [← mul_assoc,hprod,one_mul] at hmul
    have hnle : (n:ℝ) ≤ (m:ℝ) := by exact_mod_cast hnm.le
    have harg : R ≤ (m:ℝ)/((m-n:ℕ):ℝ) := by
      apply (le_div_iff₀ hmpos).2
      rw [Nat.cast_sub hnm.le]
      exact hmul.trans hnle
    have hlog := Real.log_le_log hR harg
    dsimp [R] at hlog
    rw [Real.log_exp] at hlog
    have hgain : A' < oversamplingGain m n := by
      dsimp [oversamplingGain]
      linarith
    obtain ⟨P,hP,hs,x,hx,ht⟩ := oversampled_exact_degree hnm nodes hnode hmem
    exact ⟨P,hP,hs,x,hx,hAA'.trans_lt (hgain.trans ht)⟩
  · obtain ⟨P,hP,hs,x,hx,ht⟩ := undersampled_exact_degree (le_of_not_gt hnm) nodes hA'
    refine ⟨P,hP,?_,x,hx,hAA'.trans_lt ht⟩
    intro i
    simp [hs i]

/-- Literal integer-floor formulation of Erdős 1967 Theorem 6 (stated
without proof), also restated in 1968 Theorem 4. -/
theorem erdos1967_theorem6 (A : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ᶠ n : ℕ in atTop,
        ∀ nodes : Fin ⌊(1+ε)*(n:ℝ)⌋₊ → ℝ, Function.Injective nodes →
          (∀ i, nodes i ∈ Set.Icc (-1) 1) →
          ∃ P : Polynomial ℝ, P.degree = (n:WithBot ℕ) ∧
            (∀ i, |P.eval (nodes i)| ≤ 1) ∧
            ∃ x ∈ Set.Icc (-1:ℝ) 1, A < |P.eval x| := by
  obtain ⟨ε,hε,h⟩ := erdos1967_oversampling_uniform A
  refine ⟨ε,hε,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  intro nodes hnode hmem
  have hfloor : (⌊(1+ε)*(n:ℝ)⌋₊:ℝ) ≤ (1+ε)*(n:ℝ) :=
    Nat.floor_le (by positivity)
  exact h n _ (by omega) hfloor nodes hnode hmem

#print axioms erdos1991_p259_near_critical
#print axioms erdos1967_theorem6

end ErdosDiscreteNorm
