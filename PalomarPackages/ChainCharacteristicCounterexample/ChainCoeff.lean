module
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
@[expose] public section
open Finset
open scoped BigOperators
namespace ChainChar
variable {E : Type*} [hF : Fintype E] [hD : DecidableEq E]
noncomputable def cl (M : Matroid E) (A : Finset E) : Finset E := by
  classical
  exact univ.filter (fun e => e ∈ M.closure (↑A : Set E))
noncomputable def rk (M : Matroid E) (A : Finset E) : ℕ := (M.eRk (↑A : Set E)).toNat
noncomputable def chainPolynomial (M : Matroid E) : Polynomial ℤ :=
  ∑ B : Finset E, ∑ A ∈ B.powerset, Polynomial.C ((-1 : ℤ)^(A.card+B.card)) * Polynomial.X^(2*(M.eRank.toNat) - rk M A - rk M B)
noncomputable def chainCoeff (M : Matroid E) (j : ℕ) : ℤ := (chainPolynomial M).coeff j
noncomputable def weight (M : Matroid E) (F G : Finset E) : ℤ := by
  classical
  exact ∑ B : Finset E, ∑ A ∈ B.powerset, if cl M A = F ∧ cl M B = G then (-1 : ℤ)^(A.card+B.card) else 0

omit [DecidableEq E] in
@[simp] theorem coe_cl (M : Matroid E) (A : Finset E) : (↑(cl M A) : Set E) = M.closure (↑A : Set E) := by
  simp [cl]

omit [DecidableEq E] in
theorem cl_mono (M : Matroid E) {A B : Finset E} (h : A ⊆ B) : cl M A ⊆ cl M B := by
  rw [← coe_subset, coe_cl, coe_cl]
  exact M.closure_mono (by simpa using h)

omit [DecidableEq E] in
theorem cl_self (M : Matroid E) (A : Finset E) : cl M (cl M A) = cl M A := by
  apply coe_injective
  simp

omit [DecidableEq E] in
theorem subset_cl (M : Matroid E) (hE : M.E = Set.univ) (A : Finset E) : A ⊆ cl M A := by
  rw [← coe_subset, coe_cl]
  exact M.subset_closure _ (hE.symm ▸ Set.subset_univ _)

omit [DecidableEq E] in
@[simp] theorem rk_cl (M : Matroid E) (A : Finset E) : rk M (cl M A) = rk M A := by
  simp [rk, coe_cl, M.eRk_closure_eq]

theorem weight_support (M : Matroid E) (F G : Finset E)
    (h : ¬(cl M F = F ∧ cl M G = G ∧ F ⊆ G)) : weight M F G = 0 := by
  classical
  unfold weight
  apply sum_eq_zero
  intro B hB
  apply sum_eq_zero
  intro A hA
  apply ite_eq_right
  rintro ⟨rfl,rfl⟩
  exact h ⟨cl_self M A,cl_self M B,cl_mono M (mem_powerset.mp hA)⟩

theorem chain_coeff_weight (M : Matroid E) (j : ℕ) :
    chainCoeff M j =
    ∑ F : Finset E, ∑ G : Finset E,
      if 2*M.eRank.toNat-rk M F-rk M G = j then weight M F G else 0 := by
  classical
  unfold chainCoeff chainPolynomial weight
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  let t (B A F G : Finset E) : ℤ :=
    if 2*M.eRank.toNat-rk M F-rk M G = j then
      if cl M A = F ∧ cl M B = G then (-1 : ℤ)^(A.card+B.card) else 0
    else 0
  calc
    _ = ∑ B : Finset E, ∑ A ∈ B.powerset, ∑ F : Finset E, ∑ G : Finset E, t B A F G := by
      apply sum_congr rfl
      intro B _
      apply sum_congr rfl
      intro A _
      rw [sum_eq_single (cl M A)]
      · rw [sum_eq_single (cl M B)]
        · simp [t, eq_comm]
        · intro G _ hG
          simp [t, Ne.symm hG]
        · simp
      · intro F _ hF
        apply sum_eq_zero
        intro G _
        simp [t, Ne.symm hF]
      · simp
    _ = ∑ B : Finset E, ∑ F : Finset E, ∑ G : Finset E, ∑ A ∈ B.powerset, t B A F G := by
      apply sum_congr rfl
      intro B _
      rw [sum_comm]
      apply sum_congr rfl
      intro F _
      rw [sum_comm]
    _ = ∑ F : Finset E, ∑ G : Finset E, ∑ B : Finset E, ∑ A ∈ B.powerset, t B A F G := by
      rw [sum_comm]
      apply sum_congr rfl
      intro F _
      rw [sum_comm]
    _ = _ := by
      apply sum_congr rfl
      intro F _
      apply sum_congr rfl
      intro G _
      by_cases h : 2*M.eRank.toNat-rk M F-rk M G = j <;> simp [t, h]
omit [Fintype E] in
theorem supersets_sign (A Y : Finset E) :
    (∑ B ∈ Y.powerset, if A ⊆ B then (-1 : ℤ)^(A.card+B.card) else 0)
      = if A=Y then 1 else 0 := by
  classical
  by_cases hAY : A ⊆ Y
  · rw [←sum_filter]
    calc
      _ = ∑ D ∈ (Y \ A).powerset, (-1 : ℤ)^D.card := by
        refine sum_bij (fun B _ => B \ A) ?_ ?_ ?_ ?_
        · intro B hB
          simp only [mem_filter,mem_powerset] at hB
          exact mem_powerset.mpr (sdiff_subset_sdiff_left A hB.1)
        · intro B hB C hC heq
          simp only [mem_filter,mem_powerset] at hB hC
          calc
            B = (B \ A) ∪ A := (sdiff_union_of_subset hB.2).symm
            _ = (C \ A) ∪ A := by rw [heq]
            _ = C := sdiff_union_of_subset hC.2
        · intro D hD
          have hd := mem_powerset.mp hD
          refine ⟨D∪A, ?_, ?_⟩
          · simp only [mem_filter,mem_powerset]
            exact ⟨union_subset (hd.trans sdiff_subset) hAY, subset_union_right⟩
          · ext x
            have : x ∈ D → x ∉ A := fun hx => (mem_sdiff.mp (hd hx)).2
            simp only [mem_sdiff,mem_union]
            tauto
        · intro B hB
          simp only [mem_filter,mem_powerset] at hB
          rw [card_sdiff_of_subset hB.2]
          have hc := card_le_card hB.2
          rw [show A.card+B.card = 2*A.card+(B.card-A.card) by omega, pow_add,pow_mul]
          norm_num
      _ = _ := by
        rw [sum_powerset_neg_one_pow_card]
        congr 1
        apply propext
        exact sdiff_eq_empty_iff_subset.trans ⟨fun h => Subset.antisymm hAY h, fun h => h.symm ▸ Subset.rfl⟩
  · have hne : A ≠ Y := fun h => hAY (h ▸ Subset.rfl)
    rw [ite_eq_right hne]
    apply sum_eq_zero
    intro B hB
    apply ite_eq_right
    exact fun h => hAY (h.trans (mem_powerset.mp hB))

theorem weight_cumulative (M : Matroid E) (hE : M.E=Set.univ)
    (F Y : Finset E) (hY : cl M Y = Y) :
    (∑ G ∈ Y.powerset, weight M F G) = if F=Y then 1 else 0 := by
  classical
  unfold weight
  rw [sum_comm]
  have hshift (B : Finset E) :
      (∑ G ∈ Y.powerset, ∑ A ∈ B.powerset,
        if cl M A = F ∧ cl M B = G then (-1 : ℤ)^(A.card+B.card) else 0) =
      ∑ A ∈ B.powerset, if cl M A = F ∧ B ⊆ Y then (-1 : ℤ)^(A.card+B.card) else 0 := by
    rw [sum_comm]
    apply sum_congr rfl
    intro A _
    have hb : cl M B ⊆ Y ↔ B ⊆ Y :=
      ⟨fun h => (subset_cl M hE B).trans h, fun h => hY ▸ cl_mono M h⟩
    by_cases hB : B ⊆ Y
    · rw [sum_eq_single (cl M B)]
      · simp [hB]
      · intro G _ hg
        simp [Ne.symm hg]
      · exact fun h => False.elim (h (mem_powerset.mpr (hb.mpr hB)))
    · simp only [hB, and_false, ite_false]
      apply sum_eq_zero
      intro G hG
      apply ite_eq_right
      rintro ⟨_,rfl⟩
      exact hB (hb.mp (mem_powerset.mp hG))
  simp_rw [hshift]
  -- restrict to B⊆Y, then swap to A outer
  calc
    _ = ∑ B ∈ Y.powerset, ∑ A ∈ B.powerset,
        if cl M A = F ∧ B ⊆ Y then (-1 : ℤ)^(A.card+B.card) else 0 := by
      symm
      apply sum_subset (subset_univ _)
      intro B _ hB
      apply sum_eq_zero
      intro A _
      simp [show ¬B⊆Y from fun h => hB (mem_powerset.mpr h)]
    _ = ∑ B ∈ Y.powerset, ∑ A : Finset E,
        if cl M A=F ∧ A⊆B then (-1 : ℤ)^(A.card+B.card) else 0 := by
      apply sum_congr rfl
      intro B hB
      symm
      calc
        _ = ∑ A ∈ B.powerset, if cl M A=F ∧ A⊆B then (-1 : ℤ)^(A.card+B.card) else 0 := by
          symm
          apply sum_subset (subset_univ _)
          intro A _ hA
          simp [show ¬A⊆B from fun h=>hA (mem_powerset.mpr h)]
        _ = _ := by
          apply sum_congr rfl
          intro A hA
          simp [mem_powerset.mp hB,mem_powerset.mp hA]
    _ = ∑ A : Finset E, if cl M A=F then (if A=Y then 1 else 0) else 0 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro A _
      by_cases hA : cl M A = F
      · simp only [hA,true_and,ite_true]
        exact supersets_sign A Y
      · simp [hA]
    _ = _ := by
      rw [sum_eq_single Y]
      · simp [hY,eq_comm]
      · intro A _ hA
        simp [hA]
      · simp

end ChainChar
