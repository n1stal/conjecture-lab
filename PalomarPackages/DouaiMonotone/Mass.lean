module
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace DouaiVariance
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Finite majorization lemma: every normalized mass at most 1/2 and
at most one mass greater than 1/3 imply the sharp upper bound 7/18
on sum of squares. -/
theorem sum_squares_bound (w : I → ℝ)
    (hn : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i = 1)
    (hhalf : ∀ i, w i ≤ 1/2)
    (hthird : ∀ i j, i ≠ j → 1/3 < w i → w j ≤ 1/3) :
    ∑ i, (w i)^2 ≤ 7/18 := by
  classical
  by_cases h : ∃ i, 1/3 < w i
  · obtain ⟨a,ha⟩ := h
    let S : Finset I := univ.erase a
    have hsum : (∑ i ∈ S, w i) = 1-w a := by
      have h' := sum_erase_add univ w (mem_univ a)
      change (∑ i ∈ S, w i) + w a = ∑ i, w i at h'
      linarith
    have hsqsum : (∑ i ∈ S, (w i)^2) + (w a)^2 = ∑ i, (w i)^2 :=
      sum_erase_add univ (fun i => (w i)^2) (mem_univ a)
    have hac := hhalf a
    have hS : S.Nonempty := by
      by_contra h0
      have he := not_nonempty_iff_eq_empty.mp h0
      simp [he] at hsum
      linarith
    obtain ⟨b,hb,hmax⟩ := exists_max_image S w hS
    have hbc := hthird a b (mem_erase.mp hb).1.symm ha
    have main : (∑ i ∈ S, (w i)^2) ≤ (1/3)^2+(1-w a-1/3)^2 := by
      by_cases hsmall : w b ≤ (1-w a)/2
      · calc
          (∑ i ∈ S, (w i)^2) ≤ ∑ i ∈ S, ((1-w a)/2)*w i := by
            apply sum_le_sum
            intro i hi
            have hh := (hmax i hi).trans hsmall
            nlinarith [mul_nonneg (hn i) (sub_nonneg.mpr hh)]
          _ = ((1-w a)/2)*(1-w a) := by rw [← mul_sum,hsum]
          _ ≤ _ := by nlinarith [sq_nonneg (1-w a-2/3)]
      · have hsb := sum_erase_add S w hb
        have hsq := sum_erase_add S (fun i => (w i)^2) hb
        have hrest := sum_sq_le_sq_sum_of_nonneg
          (s:=S.erase b) (f:=w) (fun i _ => hn i)
        have hr : (∑ i ∈ S.erase b, w i) = 1-w a-w b := by linarith
        rw [hr] at hrest
        have hb2 : (w b)^2+(1-w a-w b)^2 ≤ (1/3)^2+(1-w a-1/3)^2 := by
          have hpos : 0 ≤ w b+1/3-(1-w a) := by linarith
          nlinarith [mul_nonneg (sub_nonneg.mpr hbc) hpos]
        linarith
    have hopt : (w a)^2+(1/3)^2+(1-w a-1/3)^2 ≤ (7/18 : ℝ) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hac) (show 0 ≤ w a-1/6 by linarith)]
    linarith
  · have hh : ∀ i, w i ≤ 1/3 := fun i => le_of_not_gt (fun hi => h ⟨i,hi⟩)
    calc
      (∑ i, (w i)^2) ≤ ∑ i, (1/3 : ℝ)*w i := by
        apply sum_le_sum
        intro i _
        nlinarith [mul_nonneg (hn i) (sub_nonneg.mpr (hh i))]
      _ = 1/3 := by rw [← mul_sum,hs,mul_one]
      _ ≤ 7/18 := by norm_num

#print axioms sum_squares_bound
/-- Integer points obtained by a strictly positive convex combination
of surviving signed normals can only be zero. This is a geometric input. -/
def StrictUnique {d : Nat} (u : I → Fin d → ℤ) : Prop :=
  ∀ c : I → ℝ, (∀ i, 0 < c i) → (∑ i, c i) = 1 →
    ∀ z : Fin d → ℤ,
      (∀ k, (∑ i, c i * (u i k : ℝ)) = (z k : ℝ)) → z = 0

/-- Finite algebraic core: balance and the unique-interior integer-point
certificate imply the constraints on normalized masses. -/
theorem strictUnique_mass_bound {d : Nat} (u : I → Fin d → ℤ) (w : I → ℝ)
    (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1)
    (hu : ∀ i, u i ≠ 0)
    (hnoopp : ∀ i j, i ≠ j → u i ≠ -u j)
    (hbal : ∀ k, (∑ i, w i * (u i k : ℝ)) = 0)
    (huniq : StrictUnique u) :
    ∑ i, (w i)^2 ≤ (7/18 : ℝ) := by
  classical
  apply sum_squares_bound w (fun i => (hw i).le) hs
  · intro a
    by_contra! h
    let c : I → ℝ := fun i => 2*w i - if i=a then 1 else 0
    have hcp : ∀ i, 0<c i := by
      intro i
      by_cases hi : i=a
      · subst i; simp [c]; linarith
      · simp [c,hi,(hw i)]
    have hcs : ∑ i, c i = 1 := by
      simp only [c,sum_sub_distrib,← mul_sum,hs,mul_one,sum_ite_eq',mem_univ,ite_true]
      norm_num
    have hz : -u a = 0 := huniq c hcp hcs (-u a) (by
      intro k
      simp only [c,sub_mul,sum_sub_distrib,mul_assoc,← mul_sum,hbal,mul_zero,Pi.neg_apply,Int.cast_neg]
      have he : ∀ i : I, ((if i=a then 1 else 0) : ℝ) * (u i k : ℝ) =
          if i=a then (u a k : ℝ) else 0 := by
        intro i; by_cases h : i=a <;> simp [h]
      simp [he])
    exact hu a (neg_eq_zero.mp hz)
  · intro a b hab ha
    by_contra! hb
    let c : I → ℝ := fun i => 3*w i - (if i=a then 1 else 0) - (if i=b then 1 else 0)
    have hcp : ∀ i, 0<c i := by
      intro i
      by_cases h1 : i=a
      · subst i; simp [c,hab]; linarith
      · by_cases h2 : i=b
        · subst i; simp [c,hab.symm]; linarith
        · simp [c,h1,h2,hw i]
    have hcs : ∑ i, c i = 1 := by
      simp only [c,sum_sub_distrib,← mul_sum,hs,mul_one,sum_ite_eq',mem_univ,ite_true]
      norm_num
    have hZ : -u a-u b = 0 := huniq c hcp hcs (-u a-u b) (by
      intro k
      simp only [c,sub_mul,sum_sub_distrib,mul_assoc,← mul_sum,hbal,mul_zero,Pi.neg_apply,Pi.sub_apply,Int.cast_neg,Int.cast_sub]
      have he : ∀ i j : I, ((if i=j then 1 else 0) : ℝ) * (u i k : ℝ) =
          if i=j then (u j k : ℝ) else 0 := by
        intro i j; by_cases h : i=j <;> simp [h]
      simp [he])
    exact hnoopp a b hab (by
      ext k
      have he := congrFun hZ k
      change -u a k-u b k = 0 at he
      change u a k = -u b k
      omega)

/-- Conditional variance consequence. The inequality hr relates the
excess r to surviving mass, and is not derived from geometry here. -/
theorem variance_lower_bound {d : Nat} (u : I → Fin d → ℤ) (w : I → ℝ)
    (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1)
    (hu : ∀ i, u i ≠ 0)
    (hnoopp : ∀ i j, i ≠ j → u i ≠ -u j)
    (hbal : ∀ k, (∑ i, w i * (u i k : ℝ)) = 0)
    (huniq : StrictUnique u)
    (t r : ℝ) (ht : 0 ≤ t ∧ t ≤ 1)
    (hr : 1-t^2*(∑ i, (w i)^2) ≤ 12*r) :
    (11/216 : ℝ) ≤ r := by
  have h := strictUnique_mass_bound u w hw hs hu hnoopp hbal huniq
  have hsq : 0 ≤ ∑ i, (w i)^2 := sum_nonneg (fun _ _ => sq_nonneg _)
  have ht2 : t^2 ≤ 1 := by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  have hh := mul_le_mul_of_nonneg_right ht2 hsq
  nlinarith

#print axioms strictUnique_mass_bound
#print axioms variance_lower_bound
end DouaiVariance
