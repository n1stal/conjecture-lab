module
public import GHRAOneFiniteSampling
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Order.Filter.AtTopBot.Field

@[expose] public section
noncomputable section
namespace GHRAOne
open MeasureTheory Filter Set Finset
open scoped BigOperators Classical Topology
set_option maxHeartbeats 500000

variable {K : Set ℂ} {μ : Measure K}

private theorem isolation_radius {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ n : ℕ in atTop,
      Real.exp (-(γ/16)*(n:ℝ)) < min (1/2:ℝ) (1-Real.exp (-γ/8)) := by
  have hmin : 0 < min (1/2:ℝ) (1-Real.exp (-γ/8)) := by
    refine lt_min (by norm_num) ?_
    have h : Real.exp (-γ/8) < 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (by linarith)
    linarith
  have ha : Tendsto (fun n : ℕ => -(γ/16)*(n:ℝ)) atTop atBot :=
    (tendsto_const_mul_atBot_of_neg (show -(γ/16)<0 by linarith)).2
      tendsto_natCast_atTop_atTop
  exact (Real.tendsto_exp_atBot.comp ha).eventually_lt_const hmin

/-- A deterministic quantitative circle barrier for all empirically good
    roots. Repeated bad roots are retained in the product; no root-set
    distinctness or component-count proxy is substituted. -/
theorem empirical_circle {n : ℕ} (hn : 2 ≤ n) (x : Fin n → K)
    (γ : ℝ) (hγ : 0 < γ)
    (hq : Real.exp (-(γ/16)*(n:ℝ)) < min (1/2:ℝ) (1-Real.exp (-γ/8)))
    (good : Finset (Fin n))
    (hgap : ∀ i ∈ good, ∀ j : Fin n, j ≠ i →
      Real.exp (-(γ/16)*(n:ℝ)) < dist (x i) (x j))
    (hlog : ∀ i ∈ good,
      γ * ((n-1:ℕ):ℝ)/2 ≤ ∑ j ∈ Finset.univ.erase i, logKernel (x i) (x j)) :
    ∃ r : ℝ, 0 < r ∧
      (∀ i ∈ good, ∀ j : Fin n, j ≠ i → r < dist (x i) (x j)) ∧
      (∀ i ∈ good, ∀ z : ℂ, dist z (x i : ℂ) = r →
        1 ≤ ∏ j : Fin n, dist z (x j : ℂ)) := by
  let q := Real.exp (-(γ/16)*(n:ℝ))
  let r := q*q
  have hqpos : 0 < q := Real.exp_pos _
  have hqhalf : q < 1/2 := hq.trans_le (min_le_left _ _)
  have hqsmall : q < 1-Real.exp (-γ/8) := hq.trans_le (min_le_right _ _)
  have hrpos : 0 < r := mul_pos hqpos hqpos
  have hrq : r < q := by
    change q*q < q
    simpa only [mul_one] using mul_lt_mul_of_pos_left (show q < 1 by linarith) hqpos
  have hrr : Real.log r = -(γ/8)*(n:ℝ) := by
    change Real.log (q*q) = _
    rw [Real.log_mul hqpos.ne' hqpos.ne']
    dsimp only [q]
    rw [Real.log_exp]
    ring
  refine ⟨r,hrpos,fun i hi j hj=>hrq.trans (hgap i hi j hj),?_⟩
  intro i hi z hz
  have hdist (j : Fin n) (hj : j ≠ i) :
      Real.exp (-γ/8) * dist (x i : ℂ) (x j : ℂ) ≤ dist z (x j : ℂ) := by
    have hd : q < dist (x i : ℂ) (x j : ℂ) := hgap i hi j hj
    have hdpos : 0 < dist (x i : ℂ) (x j : ℂ) := hqpos.trans hd
    have hr : r ≤ q * dist (x i : ℂ) (x j : ℂ) :=
      mul_le_mul_of_nonneg_left hd.le hqpos.le
    have htri := dist_triangle_left (x i : ℂ) (x j : ℂ) z
    rw [hz] at htri
    have he := mul_le_mul_of_nonneg_right
      (show Real.exp (-γ/8) ≤ 1-q by linarith) hdpos.le
    nlinarith only [hr,htri,he]
  have hpos (j : Fin n) : 0 < dist z (x j : ℂ) := by
    by_cases hj : j=i
    · subst j
      rw [hz]
      exact hrpos
    · have hd : q < dist (x i : ℂ) (x j : ℂ) := hgap i hi j hj
      exact (mul_pos (Real.exp_pos _) (hqpos.trans hd)).trans_le (hdist j hj)
  have hone (j : Fin n) (hj : j ∈ Finset.univ.erase i) :
      logKernel (x i) (x j) - γ/8 ≤ Real.log (dist z (x j : ℂ)) := by
    have hji := (Finset.mem_erase.mp hj).1
    have hd : q < dist (x i : ℂ) (x j : ℂ) := hgap i hi j hji
    have hm := Real.log_le_log (mul_pos (Real.exp_pos _) (hqpos.trans hd))
      (hdist j hji)
    rw [Real.log_mul (Real.exp_pos _).ne' (hqpos.trans hd).ne',Real.log_exp] at hm
    change Real.log (dist (x i : ℂ) (x j : ℂ)) - γ/8 ≤ _
    linarith
  have hsum := Finset.sum_le_sum hone
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  have hleave := hlog i hi
  have hnR : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hnsub : ((n-1:ℕ):ℝ) = (n:ℝ)-1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
  have htotal : 0 ≤ ∑ j : Fin n, Real.log (dist z (x j : ℂ)) := by
    rw [← Finset.sum_erase_add Finset.univ (fun j : Fin n=>Real.log (dist z (x j : ℂ)))
      (Finset.mem_univ i), hz, hrr]
    rw [hnsub] at hsum hleave
    nlinarith [hsum,hleave,mul_nonneg hγ.le (show 0≤(n:ℝ)-2 by linarith)]
  have hp : 0 < ∏ j : Fin n, dist z (x j : ℂ) :=
    Finset.prod_pos (fun j _=>hpos j)
  rw [← Real.log_prod (fun j _=>(hpos j).ne')] at htotal
  exact (Real.log_nonneg_iff hp).1 htotal

theorem positiveLaw_many_isolated (hK : IsCompact K) (hpos : PositiveLaw μ ε)
    (hε : 0 < ε) (hε1 : ε < 1/2) :
    ∀ᶠ n : ℕ in atTop, ∃ (x : Fin n → K) (good : Finset (Fin n)) (r : ℝ),
      0 < r ∧ (1-2*ε)*(n:ℝ) ≤ (good.card:ℝ) ∧
      (∀ i ∈ good, ∀ j : Fin n, j ≠ i → r < dist (x i) (x j)) ∧
      (∀ i ∈ good, ∀ z : ℂ, dist z (x i : ℂ) = r →
        1 ≤ ∏ j : Fin n, dist z (x j : ℂ)) := by
  obtain ⟨γ,hγ,hdata⟩ := positiveLaw_many_empirical hpos hε hε1
  filter_upwards [hdata,isolation_radius hγ,eventually_ge_atTop (2:ℕ)] with n hn hq hn2
  obtain ⟨x,good,hcount,hgap,hlog⟩ := hn
  obtain ⟨r,hr,hrgap,hrcircle⟩ := empirical_circle hn2 x γ hγ hq good hgap hlog
  exact ⟨x,good,r,hr,hcount,hrgap,hrcircle⟩

#print axioms positiveLaw_many_isolated
end GHRAOne
