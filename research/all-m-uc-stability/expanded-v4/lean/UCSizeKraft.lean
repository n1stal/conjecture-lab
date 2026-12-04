import FRRising
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring.Basic

/-! Source prepared for replay. Integer-scaled Kraft defects, no transcendental
assumption, machine arithmetic or verification oracle. -/
namespace UCSizeStability
open Finset
open scoped BigOperators

private theorem one_add_le_two_pow (n : ℕ) : n+1≤2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hn : 1≤2^n := Nat.one_le_two_pow
    rw [pow_succ]
    omega

private theorem double_le_two_pow (n : ℕ) : 2*n≤2^n := by
  cases n with
  | zero => decide
  | succ n =>
    induction n with
    | zero => decide
    | succ n ih =>
      rw [pow_succ]
      omega

def freeExcess (r ℓ : ℕ) : ℤ := (ℓ:ℤ)-r

def intSlack (r ℓ : ℕ) : ℤ := (2:ℤ)^ℓ-2^r*(1+freeExcess r ℓ)

theorem intSlack_nonneg (r ℓ : ℕ) : 0≤intSlack r ℓ := by
  have hp : (0:ℤ)≤2^r := by positivity
  by_cases hr : r≤ℓ
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hr
    have ht : (t:ℤ)+1≤(2:ℤ)^t := by exact_mod_cast one_add_le_two_pow t
    have hx := mul_le_mul_of_nonneg_left ht hp
    simp only [intSlack,freeExcess,Nat.cast_add,pow_add]
    linarith only [hx]
  · have he : 1+freeExcess r ℓ≤0 := by unfold freeExcess; omega
    have hx := mul_nonpos_of_nonneg_of_nonpos hp he
    have hq : (0:ℤ)≤2^ℓ := by positivity
    unfold intSlack
    omega

theorem intSlack_pays_excess (r ℓ : ℕ) :
    (2:ℤ)^r * (freeExcess r ℓ-1) ≤ intSlack r ℓ := by
  have hp : (0:ℤ)≤2^r := by positivity
  by_cases hr : r≤ℓ
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hr
    have ht : 2*(t:ℤ)≤(2:ℤ)^t := by exact_mod_cast double_le_two_pow t
    have hx := mul_le_mul_of_nonneg_left ht hp
    simp only [intSlack, freeExcess,Nat.cast_add,pow_add]
    linarith only [hx]
  · have he : freeExcess r ℓ-1≤0 := by unfold freeExcess; omega
    exact (mul_nonpos_of_nonneg_of_nonpos hp he).trans (intSlack_nonneg r ℓ)

/-- The integrality gain for *every* selected subset of rows. -/
theorem subset_excess_bound {ι : Type*} [DecidableEq ι] (r k : ℕ)
    (F H : Finset ι) (hHF : H⊆F) (ℓ : ι→ℕ)
    (hp : (∑ i∈F,(2:ℤ)^(ℓ i))≤2^r*2^k) :
    (∑ i∈H,freeExcess r (ℓ i)) ≤
      (H.card:ℤ) + ((2:ℤ)^k - F.card - ∑ i∈F,freeExcess r (ℓ i)) := by
  have ha : (0:ℤ)<2^r := by positivity
  have hH : (∑ i∈H,2^r*(freeExcess r (ℓ i)-1))≤∑ i∈H,intSlack r (ℓ i) :=
    sum_le_sum (fun i _=>intSlack_pays_excess r (ℓ i))
  have hfull : (∑ i∈H,intSlack r (ℓ i))≤∑ i∈F,intSlack r (ℓ i) :=
    sum_le_sum_of_subset_of_nonneg hHF (fun i _ _=>intSlack_nonneg r (ℓ i))
  have h := hH.trans hfull
  have hleft : (∑ i∈H,2^r*(freeExcess r (ℓ i)-1))=
      2^r*((∑i∈H,freeExcess r (ℓ i))-(H.card:ℤ)) := by
    rw [←Finset.mul_sum]
    congr 1
    simp [Finset.sum_sub_distrib]
  have hright : (∑ i∈F,intSlack r (ℓ i))=
      (∑i∈F,(2:ℤ)^(ℓ i))-2^r*((F.card:ℤ)+∑i∈F,freeExcess r (ℓ i)) := by
    simp only [intSlack, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
    simp
  rw [hleft,hright] at h
  have hcompare : (2:ℤ)^r*((∑ i∈H,freeExcess r (ℓ i))-(H.card:ℤ)) ≤
      (2:ℤ)^r*(2^k-(F.card:ℤ)-∑i∈F,freeExcess r (ℓ i)) := by
    linarith only [h,hp]
  have hcancel := le_of_mul_le_mul_left hcompare ha
  omega

theorem free_excess_nonnegative_gap {ι : Type*} [DecidableEq ι] (r k : ℕ)
    (F : Finset ι) (ℓ : ι→ℕ)
    (hp : (∑ i∈F,(2:ℤ)^(ℓ i))≤2^r*2^k) :
    (0:ℤ)≤2^k-F.card-∑i∈F,freeExcess r (ℓ i) := by
  simpa using subset_excess_bound r k F ∅ (empty_subset _) ℓ hp

#print axioms subset_excess_bound
end UCSizeStability
