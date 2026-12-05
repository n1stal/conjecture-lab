module
public import DEF1978Remainder
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace DezaErdosFrankl1978
open scoped BigOperators

/-- The literal product bound conjectured in DEF78, Remark 4. Division
is in the reals, not a truncated integer ratio. -/
def conjecturedBound (n k q : ℕ) (L : Finset ℕ) : ℝ :=
  (q:ℝ)*∏ l ∈ L, ((n:ℝ)-(l:ℝ))/((k:ℝ)-(l:ℝ))

theorem allowedEven_eq_image (r : ℕ) :
    allowedEven r=(Finset.range r).image (fun i=>2*(i+1)) := by
  ext l
  rw [mem_allowedEven_iff,Finset.mem_image]
  constructor
  · intro h
    refine ⟨l/2-1,Finset.mem_range.mpr (by omega),by omega⟩
  · rintro ⟨i,hi,rfl⟩
    have h := Finset.mem_range.mp hi
    omega

/-- Exactly r allowed intersection sizes; the remainder exponent r−1
therefore refers to the original cardinality of L. -/
theorem allowedEven_card (r : ℕ) : (allowedEven r).card=r := by
  have hi : Function.Injective (fun i : ℕ => 2*(i+1)) := by
    intro i j h
    change 2*(i+1)=2*(j+1) at h
    omega
  rw [allowedEven_eq_image,Finset.card_image_of_injective _ hi,Finset.card_range]

private theorem choose_product (m r : ℕ) :
    (∏ i ∈ Finset.range r, (((m+3-i:ℕ):ℝ))/(((r-i:ℕ):ℝ))) =
      ((m+3).choose r:ℝ) := by
  rw [Finset.prod_div_distrib,← Nat.cast_prod,← Nat.cast_prod,
    ← Nat.descFactorial_eq_prod_range,← Nat.descFactorial_eq_prod_range,
    Nat.descFactorial_self,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
  have hne : (r.factorial:ℝ)≠0 := by exact_mod_cast r.factorial_ne_zero
  field_simp [hne]

/-- Exact identity of the formal arithmetic-progression binomial baseline
with the actual historical real product, for r no larger than m+3. -/
theorem conjecturedBound_eq_choose {m r : ℕ} (h : r≤m+3) :
    conjecturedBound (8+2*m) (2*r+2) 2 (allowedEven r) =
      ((2*(m+3).choose r:ℕ):ℝ) := by
  unfold conjecturedBound
  have hprod :
      (∏ l ∈ allowedEven r, (((8+2*m:ℕ):ℝ)-(l:ℝ))/
        (((2*r+2:ℕ):ℝ)-(l:ℝ))) =
        ((m+3).choose r:ℝ) := by
    calc
      _ = ∏ i ∈ Finset.range r, (((8+2*m:ℕ):ℝ)-((2*(i+1):ℕ):ℝ))/
          (((2*r+2:ℕ):ℝ)-((2*(i+1):ℕ):ℝ)) := by
        rw [allowedEven_eq_image,Finset.prod_image]
        intro i _ j _ he
        change 2*(i+1)=2*(j+1) at he
        omega
      _ = ∏ i ∈ Finset.range r, (((m+3-i:ℕ):ℝ))/(((r-i:ℕ):ℝ)) := by
        apply Finset.prod_congr rfl
        intro i hi
        have hir : i<r := Finset.mem_range.mp hi
        have him : i≤m+3 := hir.le.trans h
        have hL : (((8+2*m:ℕ):ℝ)-((2*(i+1):ℕ):ℝ)) =
            2*(((m+3-i:ℕ):ℝ)) := by
          rw [Nat.cast_sub him]
          push_cast
          ring
        have hR : (((2*r+2:ℕ):ℝ)-((2*(i+1):ℕ):ℝ)) =
            2*(((r-i:ℕ):ℝ)) := by
          rw [Nat.cast_sub hir.le]
          push_cast
          ring
        rw [hL,hR]
        have hd : (((r-i:ℕ):ℝ))≠0 := by
          exact_mod_cast (show r-i≠0 by omega)
        field_simp [hd]
      _ = _ := choose_product m r
  rw [hprod,Nat.cast_mul]

end DezaErdosFrankl1978
