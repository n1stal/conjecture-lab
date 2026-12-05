module
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
namespace ErdosSos1986.P2
open Finset
open scoped Classical
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The actual common neighbors of u and v. -/
noncomputable def codegPool (G : SimpleGraph α) (u v : α) : Finset α :=
  univ.filter (fun x => G.Adj u x ∧ G.Adj v x)

/-- A rooted oriented simple even cycle alternating through a(0),b(0),a(1),b(1),… .
Both orientations and rootings may be counted: this is an upper bound. -/
def CycPair (G : SimpleGraph α) {m : ℕ} (a b : Fin m → α) : Prop :=
  Function.Injective a ∧ Function.Injective b ∧ (∀ i j, a i ≠ b j) ∧
  ∀ i, G.Adj (a i) (b i) ∧ G.Adj (b i) (a (finRotate m i))

noncomputable def cycleWeight {m : ℕ} (p : α → ℚ) (a : Fin m → α) : ℚ :=
  ∏ i, p (a i)

private theorem cycleRotate_ne {m : ℕ} (hm : 2 ≤ m) (i : Fin m) :
    finRotate m i ≠ i := by
  cases m with
  | zero => omega
  | succ m =>
    intro h
    have hv := congrArg Fin.val h
    rw [coe_finRotate] at hv
    split at hv
    · rename_i hl
      subst i
      simp at hv
      omega
    · omega

private theorem cycle_left_fiber {G : SimpleGraph α} {m D : ℕ} (hm : 2 ≤ m)
    (hc : ∀ u v : α, u ≠ v → (codegPool G u v).card ≤ D) (a : Fin m → α) :
    (univ.filter (fun b => CycPair G a b)).card ≤ D^m := by
  classical
  by_cases ha : Function.Injective a
  · let pools := fun i : Fin m => codegPool G (a i) (a (finRotate m i))
    have hsub : univ.filter (fun b => CycPair G a b) ⊆ Fintype.piFinset pools := by
      intro b hb
      have h := (mem_filter.mp hb).2
      apply Fintype.mem_piFinset.mpr
      intro i
      exact mem_filter.mpr ⟨mem_univ _,(h.2.2.2 i).1,(h.2.2.2 i).2.symm⟩
    calc
      _ ≤ (Fintype.piFinset pools).card := card_le_card hsub
      _ = ∏ i, (pools i).card := Fintype.card_piFinset _
      _ ≤ ∏ _i : Fin m, D := Finset.prod_le_prod fun i _ => hc _ _ (ha.ne (Ne.symm (cycleRotate_ne hm i)))
      _ = _ := by simp
  · have he : univ.filter (fun b => CycPair G a b) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro b hb
      exact ha (mem_filter.mp hb).2.1
    simp [he]

private theorem cycle_right_fiber {G : SimpleGraph α} {m D : ℕ} (hm : 2 ≤ m)
    (hc : ∀ u v : α, u ≠ v → (codegPool G u v).card ≤ D) (b : Fin m → α) :
    (univ.filter (fun a => CycPair G a b)).card ≤ D^m := by
  classical
  by_cases hb : Function.Injective b
  · let pools := fun i : Fin m => codegPool G (b i) (b ((finRotate m).symm i))
    have hsub : univ.filter (fun a => CycPair G a b) ⊆ Fintype.piFinset pools := by
      intro a ha
      have h := (mem_filter.mp ha).2
      apply Fintype.mem_piFinset.mpr
      intro i
      apply mem_filter.mpr
      refine ⟨mem_univ _,(h.2.2.2 i).1.symm,?_⟩
      have he := (h.2.2.2 ((finRotate m).symm i)).2
      rw [Equiv.apply_symm_apply] at he
      exact he
    have hp (i : Fin m) : i ≠ (finRotate m).symm i := by
      intro e
      have e' := congrArg (finRotate m) e
      rw [Equiv.apply_symm_apply] at e'
      exact cycleRotate_ne hm i e'
    calc
      _ ≤ (Fintype.piFinset pools).card := card_le_card hsub
      _ = ∏ i, (pools i).card := Fintype.card_piFinset _
      _ ≤ ∏ _i : Fin m, D := Finset.prod_le_prod fun i _ => hc _ _ (hb.ne (hp i))
      _ = _ := by simp
  · have he : univ.filter (fun a => CycPair G a b) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      exact hb (mem_filter.mp ha).2.2.1
    simp [he]

/-- Holes in an alternating projection are independently filled at at most D sites per gap.
Weights are allowed to be arbitrary real numbers (the actual application is nonnegative). -/
theorem even_cycle_weight_le {G : SimpleGraph α} {m D : ℕ} (hm : 2 ≤ m)
    (hc : ∀ u v : α, u ≠ v → (codegPool G u v).card ≤ D) (p : α → ℚ) :
    (∑ a : Fin m → α, ∑ b : Fin m → α,
       if CycPair G a b then cycleWeight p a * cycleWeight p b else 0)
      ≤ ((D : ℚ) * (∑ x, (p x)^2))^m := by
  classical
  let w := fun a : Fin m → α => cycleWeight p a
  let R := fun a b : Fin m → α => CycPair G a b
  have hw : (∑ a, w a ^ 2) = (∑ x, (p x)^2)^m := by
    change (∑ a : Fin m → α, (∏ i, p (a i))^2) = _
    simp_rw [← Finset.prod_pow]
    calc
      _ = ∏ _i : Fin m, ∑ x : α, (p x)^2 :=
        (Fintype.prod_sum (fun (_i : Fin m) (x : α) => (p x)^2)).symm
      _ = _ := by rw [Finset.prod_const]; simp
  have hs (r : (Fin m → α) → (Fin m → α) → Prop)
      (hf : ∀ a, (univ.filter (r a)).card ≤ D^m) :
      (∑ a, ∑ b, if r a b then w a^2 else 0) ≤ ((D:ℚ)*(∑ x,(p x)^2))^m := by
    calc
      _ = ∑ a, ((univ.filter (r a)).card : ℚ) * w a^2 := by
        apply sum_congr rfl
        intro a _
        rw [← Finset.sum_filter]
        simp
      _ ≤ ∑ a, (D:ℚ)^m * w a^2 := by
        apply sum_le_sum
        intro a _
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        exact_mod_cast hf a
      _ = _ := by rw [← Finset.mul_sum, hw, mul_pow]
  have h1 := hs R (cycle_left_fiber hm hc)
  have h2 := hs (fun b a => R a b) (cycle_right_fiber hm hc)
  have hs2 : (∑ a, ∑ b, if R a b then w b^2 else 0) ≤
      ((D:ℚ)*(∑ x,(p x)^2))^m := by
    rw [Finset.sum_comm]
    exact h2
  have he : (∑ a, ∑ b, if R a b then w a*w b else 0) +
           (∑ a, ∑ b, if R a b then w a*w b else 0) ≤
           (∑ a, ∑ b, if R a b then w a^2 else 0) + (∑ a, ∑ b, if R a b then w b^2 else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    apply sum_le_sum
    intro a _
    apply sum_le_sum
    intro b _
    by_cases h : R a b
    · simp only [if_pos h]
      nlinarith [sq_nonneg (w a - w b)]
    · simp [h]
  change (∑ a, ∑ b, if R a b then w a*w b else 0) ≤ _
  linarith

end ErdosSos1986.P2
