module
public import BE1974EulerBase
public import BE1974Base
public import Mathlib.Tactic.NormNum

@[expose] public section
namespace BenkoskiErdos1974
open Finset
open scoped BigOperators Classical

/-- The prime reciprocal lower bound after removing an arbitrary fixed
initial set.  Derived without an asymptotic prime counting theorem. -/
theorem prime_reciprocal_lower (T : ℕ) :
    ∃ C : ℝ, ∀ y : ℕ, max 2 T ≤ y →
      Real.log (Real.log ((y:ℝ)+1)) ≤ C + ∑ p∈primeWindow T y,(p:ℝ)⁻¹ := by
  classical
  refine ⟨Real.log 2 + ∑ p∈allPrimeSet T,(p:ℝ)⁻¹,?_⟩
  intro y hy
  have hT : T ≤ y := (le_max_right 2 T).trans hy
  have hy2 : 2 ≤ y := (le_max_left 2 T).trans hy
  have hd : Disjoint (allPrimeSet T) (primeWindow T y) := by
    refine Finset.disjoint_left.mpr ?_
    intro p hp hq
    have h1 := (mem_Icc.mp (mem_filter.mp hp).1).2
    have h2 := (mem_Icc.mp (mem_filter.mp hq).1).1
    omega
  have he : allPrimeSet T ∪ primeWindow T y = allPrimeSet y := by
    ext p
    simp only [allPrimeSet,primeWindow,mem_union,mem_filter,mem_Icc]
    constructor
    · intro h
      rcases h with h|h
      · exact ⟨⟨h.1.1,h.1.2.trans hT⟩,h.2⟩
      · exact ⟨⟨by omega,h.1.2⟩,h.2⟩
    · intro h
      by_cases hp : p ≤ T
      · exact Or.inl ⟨⟨h.1.1,hp⟩,h.2⟩
      · exact Or.inr ⟨⟨by omega,h.1.2⟩,h.2⟩
  have h := full_prime_reciprocal_lower y hy2
  rw [← he,Finset.sum_union hd] at h
  linarith

theorem primeWeight_ge (p : ℕ) (hp : 0 < p) :
    (3/2:ℝ)*(p:ℝ)⁻¹ - (9/4:ℝ)*((p:ℝ)^2)⁻¹ ≤ primeWeight p := by
  have h : (0:ℝ) < p := by exact_mod_cast hp
  unfold primeWeight
  field_simp [h.ne',show (p:ℝ)+3/2 ≠ 0 by positivity]
  nlinarith

theorem mean_primeWeight_lower (T : ℕ) :
    ∃ C : ℝ, ∀ y : ℕ, max 2 T ≤ y →
      (3/2:ℝ)*Real.log (Real.log ((y:ℝ)+1))≤
        C+∑ p∈primeWindow T y, primeWeight p := by
  obtain ⟨C,hC⟩ := prime_reciprocal_lower T
  refine ⟨(3/2:ℝ)*C+9/2,?_⟩
  intro y hy
  have hs : (primeWindow T y) ⊆ Icc 1 y := by
    intro p hp
    have hp' := mem_Icc.mp (mem_filter.mp hp).1
    exact mem_Icc.mpr ⟨by omega,hp'.2⟩
  have hs2 : (∑ p∈primeWindow T y,((p:ℝ)^2)⁻¹)≤2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _=>by positivity)).trans
      (square_inverse_sum_le_two y)
  have hweights : (3/2:ℝ)*(∑ p∈primeWindow T y,(p:ℝ)⁻¹) -
        (9/4:ℝ)*(∑ p∈primeWindow T y,((p:ℝ)^2)⁻¹) ≤
        (∑ p∈primeWindow T y,primeWeight p) := by
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun p hp=>primeWeight_ge p (mem_filter.mp hp).2.pos
  have h := hC y hy
  linarith

end BenkoskiErdos1974
