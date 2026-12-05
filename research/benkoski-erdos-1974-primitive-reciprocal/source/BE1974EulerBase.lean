module
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

@[expose] public section
namespace BenkoskiErdos1974
open Finset
open scoped BigOperators Classical

/-- The finite inverse-square sum has a uniform elementary bound. -/
theorem square_inverse_sum_bound (y : ℕ) (hy : 1 ≤ y) :
    (∑ m ∈ Icc 1 y, ((m : ℝ)^2)⁻¹) ≤ 2 - (y : ℝ)⁻¹ := by
  induction y, hy using Nat.le_induction with
  | base => norm_num
  | succ y hy ih =>
    have hsplit : (∑ m ∈ Icc 1 (y+1), ((m : ℝ)^2)⁻¹) =
        (∑ m ∈ Icc 1 y, ((m : ℝ)^2)⁻¹) + (((y+1 : ℕ) : ℝ)^2)⁻¹ :=
      sum_Icc_succ_top (by omega) _
    have hyR : 0 < (y : ℝ) := by exact_mod_cast (show 0 < y by omega)
    have hstep : (((y+1 : ℕ) : ℝ)^2)⁻¹ ≤ (y : ℝ)⁻¹ - (((y+1 : ℕ) : ℝ))⁻¹ := by
      push_cast
      field_simp [hyR.ne', show (y:ℝ)+1 ≠ 0 by positivity]
      nlinarith
    rw [hsplit]
    linarith

theorem square_inverse_sum_le_two (y : ℕ) :
    (∑ m ∈ Icc 1 y, ((m : ℝ)^2)⁻¹) ≤ 2 := by
  by_cases h : 1 ≤ y
  · exact (square_inverse_sum_bound y h).trans (sub_le_self _ (by positivity))
  · have : y=0 := by omega
    simp [this]

/-- All primes at most the cutoff. -/
def allPrimeSet (y : ℕ) : Finset ℕ := (Icc 1 y).filter Nat.Prime

/-- Every positive integer at most y can be encoded by its square
factor and its squarefree prime support. -/
theorem squarefree_box_rep (y n : ℕ) (hn : n ∈ Icc 1 y) :
    ∃ t : ℕ × Finset ℕ, t ∈ (Icc 1 y) ×ˢ (allPrimeSet y).powerset ∧
      t.1^2 * (∏ p ∈ t.2, p) = n := by
  classical
  have hp : 0 < n := by have := (mem_Icc.mp hn).1; omega
  obtain ⟨a,b,ha,hb,hab,hsf⟩ := Nat.sq_mul_squarefree_of_pos hp
  have hb1 : 1 ≤ b := hb
  have ha1 : 1 ≤ a := ha
  have hb2 : b ≤ b^2 := by nlinarith
  have hbN : b ≤ n := by
    calc b ≤ b^2 := hb2
         _ ≤ b^2 * a := by simpa using Nat.mul_le_mul_left (b^2) ha1
         _ = n := hab
  have haN : a ≤ n := by
    have hh : 1 ≤ b^2 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (Nat.ne_of_gt hb))
    calc a = 1*a := (one_mul _).symm
         _ ≤ b^2*a := Nat.mul_le_mul_right _ hh
         _ = n := hab
  refine ⟨(b,a.primeFactors),mem_product.mpr ⟨mem_Icc.mpr ⟨hb1,hbN.trans (mem_Icc.mp hn).2⟩,
     mem_powerset.mpr ?_⟩,?_⟩
  · intro p hp'
    have hpp := Nat.prime_of_mem_primeFactors hp'
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpp.one_le,
      (Nat.le_of_mem_primeFactors hp').trans (haN.trans (mem_Icc.mp hn).2)⟩,hpp⟩
  · simpa only [Nat.prod_primeFactors_of_squarefree hsf] using hab

theorem box_weight_eq_inverse {n : ℕ} (t : ℕ × Finset ℕ)
    (h : t.1^2 * (∏ p ∈ t.2, p) = n) :
    ((t.1 : ℝ)^2)⁻¹ * (∏ p ∈ t.2, (p : ℝ)⁻¹) = (n : ℝ)⁻¹ := by
  have hR : (t.1 : ℝ)^2 * (∏ p ∈ t.2, (p : ℝ)) = (n : ℝ) := by
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_prod] using congrArg (fun x : ℕ => (x : ℝ)) h
  rw [Finset.prod_inv_distrib, ← mul_inv, hR]

/-- Elementary harmonic upper bound in terms of the squarefree Euler
product. Only the finite squarefree decomposition is needed here. -/
theorem harmonic_le_squarefree_product (y : ℕ) :
    (∑ n∈Icc 1 y, (n : ℝ)⁻¹) ≤
      2 * (∏ p ∈ allPrimeSet y, (1+(p : ℝ)⁻¹)) := by
  classical
  let I := Icc 1 y
  let P := allPrimeSet y
  let B := I ×ˢ P.powerset
  let w : ℕ × Finset ℕ → ℝ := fun t =>
      ((t.1 : ℝ)^2)⁻¹ * (∏ p ∈ t.2, (p : ℝ)⁻¹)
  let c : ℕ → ℕ × Finset ℕ := fun n =>
    if hn : n ∈ I then Classical.choose (squarefree_box_rep y n hn) else (1,∅)
  have hcode (n : ℕ) (hn : n ∈ I) :
      c n ∈ B ∧ (c n).1^2*(∏ p ∈ (c n).2,p)=n := by
    unfold c
    rw [dite_eq_left hn]
    exact Classical.choose_spec (squarefree_box_rep y n hn)
  have hi : Set.InjOn c ↑I := by
    intro n hn m hm he
    exact ((hcode n hn).2.symm.trans (congrArg
      (fun t : ℕ × Finset ℕ => t.1^2 * (∏ p∈t.2,p)) he)).trans (hcode m hm).2
  have hsub : I.image c ⊆ B := by
    intro t ht
    obtain ⟨n,hn,rfl⟩ := mem_image.mp ht
    exact (hcode n hn).1
  have hw : ∀ t : ℕ × Finset ℕ, 0 ≤ w t := by intro t; unfold w; positivity
  have hpos : 0 ≤ ∏ p ∈ P, (1 + (p : ℝ)⁻¹) := by positivity
  change (∑ n∈I, (n : ℝ)⁻¹) ≤ 2 * (∏ p∈P, (1+(p:ℝ)⁻¹))
  calc
    _ = ∑ t ∈ I.image c, w t := by
      rw [sum_image hi]
      apply sum_congr rfl
      intro n hn
      exact (box_weight_eq_inverse (c n) (hcode n hn).2).symm
    _ ≤ ∑ t ∈ B, w t := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun t _ _=>hw t)
    _ = (∑ b ∈ I, ((b:ℝ)^2)⁻¹) *
        (∏ p ∈ P, (1+(p:ℝ)⁻¹)) := by
      unfold B w
      rw [Finset.sum_product]
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul]
      congr 1
      simpa only [Finset.prod_const_one, mul_one, add_comm] using
        (Finset.prod_add (fun p : ℕ => (p:ℝ)⁻¹) (fun _ => (1:ℝ)) P).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (square_inverse_sum_le_two y) hpos

theorem full_prime_reciprocal_lower (y : ℕ) (hy : 2 ≤ y) :
    Real.log (Real.log ((y : ℝ)+1)) ≤ Real.log 2 +
       ∑ p ∈ allPrimeSet y, (p : ℝ)⁻¹ := by
  classical
  have hyR : (1:ℝ) < (y:ℝ)+1 := by
    have hh : (2:ℝ) ≤ (y:ℝ) := by exact_mod_cast hy
    linarith
  have hl : 0 < Real.log ((y:ℝ)+1) := Real.log_pos hyR
  have hh : Real.log ((y:ℝ)+1) ≤ ∑ n∈Icc 1 y,(n:ℝ)⁻¹ := by
    simpa only [Nat.cast_add,Nat.cast_one,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,
      Rat.cast_natCast] using log_add_one_le_harmonic y
  have hp : ∀ p∈allPrimeSet y, 0 < 1+(p:ℝ)⁻¹ := by intro p hp; positivity
  have hne : (∏ p∈allPrimeSet y, (1+(p:ℝ)⁻¹)) ≠ 0 :=
    (Finset.prod_pos hp).ne'
  calc
    _ ≤ Real.log (2*(∏ p∈allPrimeSet y,(1+(p:ℝ)⁻¹))) :=
      Real.log_le_log hl (hh.trans (harmonic_le_squarefree_product y))
    _ = Real.log 2 + ∑ p∈allPrimeSet y, Real.log (1+(p:ℝ)⁻¹) := by
      rw [Real.log_mul (by norm_num) hne,Real.log_prod (fun p hp'=>(hp p hp').ne')]
    _ ≤ _ := by
      apply add_le_add_right
      apply sum_le_sum
      intro p hp'
      simpa only [add_sub_cancel_left] using Real.log_le_sub_one_of_pos (hp p hp')

end BenkoskiErdos1974
