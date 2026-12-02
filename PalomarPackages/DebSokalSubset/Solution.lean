module
public import ThirdSubsetRoots
public import SubsetHankelAll
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Tactic.IntervalCases
@[expose] public section
namespace ThirdSubset
open Polynomial
/-- The independently normalized third-order recurrence is exactly the order-three specialization. -/
theorem recurrence_agrees (n k : ℕ) : ThirdSubset.S n k = SubsetHankel.S 2 n k := rfl

theorem row_agrees (n : ℕ) :
    (SubsetHankel.row 2 n).map (algebraMap ℚ ℝ) = row n := by
  unfold SubsetHankel.row row
  change Polynomial.mapRingHom (algebraMap ℚ ℝ) _ = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  simp [recurrence_agrees]

/-- The remaining nonreal-root case of Deb–Sokal §7.1, for every n≥4. -/
theorem subset_nonreal_complex (n : ℕ) (hn : 4 ≤ n) :
    ∃ z : ℂ, (row n |>.map Complex.ofRealHom).IsRoot z ∧ z.im ≠ 0 := by
  by_contra! h
  apply subset_nonreal n hn
  apply Polynomial.Splits.of_splits_map Complex.ofRealHom (IsAlgClosed.splits _)
  intro z hz
  have he := (Polynomial.mem_roots'.mp hz).2
  have hi := h z he
  refine ⟨z.re, ?_⟩
  apply Complex.ext
  · simp
  · simp [hi]

/-- The threshold is exact: rows zero through three are real-rooted. -/
theorem subset_splits_iff (n : ℕ) : (row n).Splits ↔ n ≤ 3 := by
  constructor
  · intro h
    by_contra! hn
    exact subset_nonreal n (by omega) h
  · intro hn
    interval_cases n
    · have h : row 0 = C 1 := by norm_num [row,S,SubsetHankel.S,Finset.sum_range_succ]
      rw [h]
      exact Polynomial.Splits.C _
    · have h : row 1 = X := by norm_num [row,S,SubsetHankel.S,Finset.sum_range_succ,← Polynomial.C_mul_X_eq_monomial]
      rw [h]
      exact Polynomial.Splits.X
    · have h : row 2 = X * (C 10 * (X - C (-(1:ℝ)/10))) := by
        norm_num [row,S,SubsetHankel.S,Finset.sum_range_succ,Nat.choose,← Polynomial.C_mul_X_pow_eq_monomial]
        have hC : (10:ℝ[X]) * C ((1:ℝ)/10) = 1 := by
          rw [← Polynomial.C_ofNat 10, ← map_mul]
          norm_num
        rw [Polynomial.C_ofNat 10, mul_add, hC]
        ring
      rw [h]
      exact (Polynomial.Splits.X).mul ((Polynomial.Splits.C 10).mul (Polynomial.Splits.X_sub_C _))
    · have h : row 3 = X * (C 280 * X^2 + C 35 * X + 1) := by
        norm_num [row,S,SubsetHankel.S,Finset.sum_range_succ,Nat.choose,← Polynomial.C_mul_X_pow_eq_monomial]
        norm_num only [Polynomial.C_ofNat]
        ring
      rw [h]
      apply Polynomial.Splits.mul Polynomial.Splits.X
      let a : ℝ := (-35 + Real.sqrt 105)/560
      let b : ℝ := (-35 - Real.sqrt 105)/560
      have ha : (Real.sqrt 105)^2 = 105 := Real.sq_sqrt (by norm_num)
      have hsum : a+b = -(35:ℝ)/280 := by dsimp [a,b]; ring
      have hprod : a*b = (1:ℝ)/280 := by
        dsimp [a,b]
        nlinarith
      have he : C (280:ℝ)*X^2+C 35*X+1 = C 280*(X-C a)*(X-C b) := by
        have hCsum : C (a+b) = C (-(35:ℝ)/280) := congrArg C hsum
        have hCprod : C (a*b) = C ((1:ℝ)/280) := congrArg C hprod
        rw [map_add] at hCsum
        rw [map_mul] at hCprod
        calc
          _ = C 280 * X^2 + C 280 * (-C (a+b)) * X + C 280 * C (a*b) := by
            rw [hsum,hprod,← map_neg,← map_mul,← map_mul]; norm_num
          _ = _ := by
            rw [map_add,map_mul]
            ring
      rw [he]
      exact ((Polynomial.Splits.C _).mul (Polynomial.Splits.X_sub_C _)).mul (Polynomial.Splits.X_sub_C _)

#print axioms row_agrees
#print axioms subset_splits_iff
#print axioms subset_nonreal_complex
end ThirdSubset
