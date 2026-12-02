module
public import Numeric
public import Roots
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Tactic.FieldSimp
@[expose] public section

open Polynomial Finset
namespace FerroniIndependence

noncomputable def H : ℝ[X] := ∑ j ∈ range 565, monomial j (hcoeff j : ℝ)

theorem coeff_H (j : ℕ) : H.coeff j = if j ≤ 564 then (hcoeff j : ℝ) else 0 := by
  by_cases h : j ≤ 564
  · simp [H, Polynomial.coeff_monomial, Finsupp.single_apply, h, show j < 565 by omega]
  · simp [H, Polynomial.coeff_monomial, Finsupp.single_apply, h, show ¬ j < 565 by omega]

theorem H_degree : H.natDegree = 564 := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [coeff_H, ite_eq_right (by omega)]
  · rw [coeff_H, ite_eq_left le_rfl]
    exact_mod_cast hcoeff_top_ne_zero

noncomputable def polyList : List ℤ → ℝ[X]
  | [] => 0
  | a::as => C (a:ℝ) + X * polyList as

theorem polyList_coeff (l : List ℤ) (k : ℕ) :
    (polyList l).coeff k = ((l[k]?.getD 0 : ℤ) : ℝ) := by
  induction l generalizing k with
  | nil => simp [polyList]
  | cons a l ih =>
    cases k with
    | zero => simp [polyList]
    | succ k => simp only [polyList, coeff_add, coeff_C, Nat.succ_ne_zero, ite_false, zero_add, coeff_X_mul, ih, List.getElem?_cons_succ]

theorem triple_eval (x : ℤ) (l : List ℤ) :
    (polyList l).eval (x:ℝ) = (triple x l).1 ∧
    (polyList l).derivative.eval (x:ℝ) = (triple x l).2.1 ∧
    (polyList l).derivative.derivative.eval (x:ℝ) = (triple x l).2.2 := by
  induction l with
  | nil => simp [polyList, triple]
  | cons a l ih =>
    obtain ⟨h0,h1,h2⟩ := ih
    simp [polyList, triple, derivative_mul, h0,h1,h2]
    ring

theorem coeffs_get (k : ℕ) :
  (coeffs[k]?.getD 0) = if k < 565 then hcoeff (564-k) * (318096:ℤ)^(564-k) else 0 := by
  by_cases hk : k < 565
  · simp [coeffs, hk]
  · simp [coeffs, hk]

theorem scaled_reverse :
    polyList coeffs = C ((318096:ℝ)^564) * H.reverse.comp (C (1/(318096:ℝ))*X) := by
  ext k
  rw [polyList_coeff, coeffs_get, coeff_C_mul, comp_C_mul_X_coeff, Polynomial.coeff_reverse, H_degree]
  by_cases hk : k < 565
  · rw [ite_eq_left hk, revAt_le (by omega), coeff_H, ite_eq_left (by omega)]
    push_cast
    rw [show (318096:ℝ)^564 = (318096:ℝ)^(564-k) * (318096:ℝ)^k by rw [← pow_add]; congr 1; omega]
    rw [one_div, inv_pow]
    field_simp
  · rw [ite_eq_right hk, revAt_eq_self_of_lt (by omega),
      coeff_H, ite_eq_right (by omega)]
    simp

theorem H_not_split : ¬ H.Splits := by
  intro hs
  have hrev := split_reverse hs
  have hcomp := hrev.comp_of_natDegree_le_one (g := C (1/(318096:ℝ))*X)
    (by simp)
  have hscaled := hcomp.C_mul ((318096:ℝ)^564)
  rw [← scaled_reverse] at hscaled
  have hl := laguerre_split hscaled (-481)
  obtain ⟨h0,h1,h2⟩ := triple_eval (-481) coeffs
  simp only [laguerre] at hl
  push_cast at h0 h1 h2
  rw [h0,h1,h2] at hl
  have hcert : ((triple (-481) coeffs).2.1:ℝ)^2 < ((triple (-481) coeffs).1:ℝ) * ((triple (-481) coeffs).2.2:ℝ) := by
    have h := (Int.cast_lt (R := ℝ)).2 laguerre_certificate
    simpa only [Int.cast_pow, Int.cast_mul] using h
  exact (not_lt_of_ge (sub_nonneg.mp hl)) hcert

#print axioms H_not_split
end FerroniIndependence
