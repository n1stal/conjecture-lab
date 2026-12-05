module
public import ES1976GapBase
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
noncomputable section

open scoped BigOperators

namespace ErdosSimonovits1976

/-- One edge is retained precisely when its independent finite label is zero. -/
noncomputable def selectedEdges {m q R : ℕ}
    (l : Fin m × Fin q → Fin R) : Finset (Fin m × Fin q) :=
  Finset.univ.filter (fun e => (l e).val = 0)

/-- All complete rectangles of the prescribed side size present in the selected edges. -/
noncomputable def badRects {m q : ℕ} (s : ℕ)
    (E : Finset (Fin m × Fin q)) : Finset (Finset (Fin m) × Finset (Fin q)) :=
  ((Finset.univ.powersetCard s).product (Finset.univ.powersetCard s)).filter
    (fun AB => AB.1.product AB.2 ⊆ E)

private theorem zeroLabelCount {α : Type*} [Fintype α] [DecidableEq α]
    (R : ℕ) (hR : 0 < R) (S : Finset α) :
    (((Finset.univ : Finset (α → Fin R)).filter
        (fun l => ∀ i ∈ S, (l i).val = 0)).card : ℝ) =
      (R : ℝ) ^ Fintype.card α / (R : ℝ) ^ S.card := by
  classical
  let z : Fin R := ⟨0, hR⟩
  let F : α → Finset (Fin R) := fun i => if i ∈ S then {z} else Finset.univ
  have hfilter : ((Finset.univ : Finset (α → Fin R)).filter
        (fun l => ∀ i ∈ S, (l i).val = 0)) = Fintype.piFinset F := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro hl i
      by_cases hi : i ∈ S
      · have hz : l i = z := Fin.ext (hl i hi)
        simp [F, hi, hz]
      · simp [F, hi]
    · intro hl i hi
      have hz : l i = z := by
        simpa only [F, ite_eq_left hi, Finset.mem_singleton] using hl i
      exact congrArg Fin.val hz
  have hprodF : (∏ i : α, (F i).card) = ∏ i : α, (if i ∈ S then 1 else R) := by
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i ∈ S <;> simp [F, hi]
  have hprodS : R ^ S.card = ∏ i : α, (if i ∈ S then R else 1) := by
    rw [Finset.prod_ite_mem_eq]
    simp
  have hc : (((Finset.univ : Finset (α → Fin R)).filter
        (fun l => ∀ i ∈ S, (l i).val = 0)).card) * R ^ S.card =
        R ^ Fintype.card α := by
    rw [hfilter, Fintype.card_piFinset, hprodF, hprodS, ← Finset.prod_mul_distrib]
    calc
      (∏ i : α, (if i ∈ S then 1 else R) * (if i ∈ S then R else 1)) =
          ∏ _i : α, R := by
        apply Finset.prod_congr rfl
        intro i _
        by_cases hi : i ∈ S <;> simp [hi]
      _ = R ^ Fintype.card α := by simp
  have hr : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  apply (eq_div_iff (pow_ne_zero _ hr.ne')).2
  exact_mod_cast hc

/-- Finite double counting for a family of specified edge subsets. -/
private theorem sum_label_counts {α β : Type*} [Fintype α] [DecidableEq α]
    [DecidableEq β] (R : ℕ) (hR : 0 < R) (B : Finset β)
    (T : β → Finset α) :
    (∑ l : α → Fin R, ((B.filter (fun b => ∀ i ∈ T b, (l i).val = 0)).card : ℝ)) =
      ∑ b ∈ B, (R : ℝ) ^ Fintype.card α / (R : ℝ) ^ (T b).card := by
  classical
  calc
    (∑ l : α → Fin R, ((B.filter (fun b => ∀ i ∈ T b, (l i).val = 0)).card : ℝ)) =
        ∑ l : α → Fin R, ∑ b ∈ B, if ∀ i ∈ T b, (l i).val = 0 then (1 : ℝ) else 0 := by
      simp only [Finset.natCast_card_filter]
    _ = ∑ b ∈ B, ∑ l : α → Fin R, if ∀ i ∈ T b, (l i).val = 0 then (1 : ℝ) else 0 :=
      Finset.sum_comm
    _ = _ := by simp only [Finset.sum_boole, zeroLabelCount R hR]

private theorem sum_selectedEdges (m q R : ℕ) (hR : 0 < R) :
    (∑ l : Fin m × Fin q → Fin R, ((selectedEdges l).card : ℝ)) =
      (R : ℝ) ^ (m*q) * ((m : ℝ)*q/(R : ℝ)) := by
  classical
  have h := sum_label_counts R hR (Finset.univ : Finset (Fin m × Fin q))
    (fun e => ({e} : Finset (Fin m × Fin q)))
  calc
    (∑ l : Fin m × Fin q → Fin R, ((selectedEdges l).card : ℝ)) =
        ∑ e : Fin m × Fin q, (R : ℝ) ^ (m*q) / (R : ℝ) := by
      simpa only [selectedEdges, Finset.mem_singleton, forall_eq, Finset.card_singleton,
        pow_one, Fintype.card_prod, Fintype.card_fin] using h
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_mul]
      ring

private theorem sum_badRects_le (m q s R : ℕ) (hR : 0 < R) :
    (∑ l : Fin m × Fin q → Fin R, ((badRects s (selectedEdges l)).card : ℝ)) ≤
      (R : ℝ) ^ (m*q) * ((m : ℝ)^s * (q : ℝ)^s / (R : ℝ)^(s*s)) := by
  classical
  let B : Finset (Finset (Fin m) × Finset (Fin q)) :=
    (Finset.univ.powersetCard s).product (Finset.univ.powersetCard s)
  have h := sum_label_counts R hR B (fun AB => AB.1.product AB.2)
  have hsize (AB : Finset (Fin m) × Finset (Fin q)) (hAB : AB ∈ B) :
      (AB.1.product AB.2).card = s*s := by
    have hp := Finset.mem_product.mp hAB
    rw [Finset.product_eq_sprod, Finset.card_product, (Finset.mem_powersetCard.mp hp.1).2,
      (Finset.mem_powersetCard.mp hp.2).2]
  have hsum : (∑ l : Fin m × Fin q → Fin R, ((badRects s (selectedEdges l)).card : ℝ)) =
      ∑ AB ∈ B, (R : ℝ) ^ (m*q) / (R : ℝ)^(AB.1.product AB.2).card := by
    simpa only [badRects, B, selectedEdges, Finset.subset_iff, Finset.mem_filter,
      Finset.mem_univ, true_and, Fintype.card_prod, Fintype.card_fin] using h
  have hcard : (B.card : ℝ) ≤ (m : ℝ)^s * (q : ℝ)^s := by
    have hm := Nat.choose_le_pow m s
    have hq := Nat.choose_le_pow q s
    have hc : B.card ≤ m^s * q^s := by
      simpa only [B, Finset.product_eq_sprod, Finset.card_product, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin] using Nat.mul_le_mul hm hq
    exact_mod_cast hc
  have hn : 0 ≤ (R : ℝ)^(m*q) / (R : ℝ)^(s*s) := by positivity
  calc
    (∑ l : Fin m × Fin q → Fin R, ((badRects s (selectedEdges l)).card : ℝ)) =
        ∑ AB ∈ B, (R : ℝ)^(m*q) / (R : ℝ)^(s*s) := by
      rw [hsum]
      apply Finset.sum_congr rfl
      intro AB hAB
      rw [hsize AB hAB]
    _ = (B.card : ℝ) * ((R : ℝ)^(m*q)/(R : ℝ)^(s*s)) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((m : ℝ)^s*(q : ℝ)^s) * ((R : ℝ)^(m*q)/(R : ℝ)^(s*s)) :=
      mul_le_mul_of_nonneg_right hcard hn
    _ = _ := by ring

/-- An outcome attaining the lower bound for edges minus complete rectangles,
proved by averaging over all finite independent edge labels. -/
theorem exists_edges_expectation (m q s R : ℕ) (hR : 0 < R) :
    ∃ E : Finset (Fin m × Fin q),
      ((m : ℝ)*q/(R : ℝ) - (m : ℝ)^s*(q : ℝ)^s/(R : ℝ)^(s*s)) ≤
        (E.card : ℝ) - ((badRects s E).card : ℝ) := by
  classical
  let A := (m : ℝ)*q/(R : ℝ) - (m : ℝ)^s*(q : ℝ)^s/(R : ℝ)^(s*s)
  let D : (Fin m × Fin q → Fin R) → ℝ :=
    fun l => ((selectedEdges l).card : ℝ) - ((badRects s (selectedEdges l)).card : ℝ)
  have hcount : Fintype.card (Fin m × Fin q → Fin R) = R^(m*q) := by
    simp
  have hlower : (R : ℝ)^(m*q)*A ≤ ∑ l, D l := by
    dsimp only [D, A]
    rw [Finset.sum_sub_distrib, sum_selectedEdges m q R hR, mul_sub]
    exact sub_le_sub_left (sum_badRects_le m q s R hR) _
  by_contra hn
  have hn' : ∀ l : Fin m × Fin q → Fin R, D l < A := by
    intro l
    apply lt_of_not_ge
    intro h
    exact hn ⟨selectedEdges l, h⟩
  have hne : (Finset.univ : Finset (Fin m × Fin q → Fin R)).Nonempty :=
    ⟨fun _ => ⟨0,hR⟩, Finset.mem_univ _⟩
  have hu : (∑ l, D l) < ∑ _l : Fin m × Fin q → Fin R, A :=
    Finset.sum_lt_sum_of_nonempty hne (fun l _ => hn' l)
  have heq : (∑ _l : Fin m × Fin q → Fin R, A) = (R : ℝ)^(m*q)*A := by
    simp only [Finset.sum_const, Finset.card_univ, hcount, nsmul_eq_mul, Nat.cast_pow]
  rw [heq] at hu
  exact (not_lt_of_ge hlower) hu

end ErdosSimonovits1976
