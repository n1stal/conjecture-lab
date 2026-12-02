module
public import FaceRestriction
@[expose] public section
namespace LWWReal
open Finset Classical
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {E:Type*} [Fintype E] [DecidableEq E]

theorem interval_alt (C Z:Finset E) (h:C⊆Z) :
    (∑ D∈Z.powerset.filter (fun D=>C⊆D),(-1:ℤ)^D.card)= if C=Z then (-1:ℤ)^C.card else 0 := by
  have hsum : (∑ B∈(Z\C).powerset,(-1:ℤ)^C.card * (-1:ℤ)^B.card) =
      ∑ D∈Z.powerset.filter (fun D=>C⊆D),(-1:ℤ)^D.card := by
    apply sum_bij (fun B _=>B∪C)
    · intro B hB
      refine mem_filter.mpr ⟨mem_powerset.mpr ?_,subset_union_right⟩
      exact union_subset ((mem_powerset.mp hB).trans sdiff_subset) h
    · intro B hB B' hB' hEq
      have hdis : Disjoint B C := disjoint_of_subset_left (mem_powerset.mp hB) disjoint_sdiff_self_left
      have hdis' : Disjoint B' C := disjoint_of_subset_left (mem_powerset.mp hB') disjoint_sdiff_self_left
      ext x
      constructor
      · intro hx
        have hmem : x∈B'∪C := hEq ▸ mem_union_left _ hx
        rcases mem_union.mp hmem with h'|h'
        · exact h'
        · exact False.elim (disjoint_left.mp hdis hx h')
      · intro hx
        have hmem : x∈B∪C := hEq.symm ▸ mem_union_left _ hx
        rcases mem_union.mp hmem with h'|h'
        · exact h'
        · exact False.elim (disjoint_left.mp hdis' hx h')
    · intro D hD
      have hD' := mem_filter.mp hD
      refine ⟨D\C,mem_powerset.mpr ?_,sdiff_union_of_subset hD'.2⟩
      intro x hx
      exact mem_sdiff.mpr ⟨(mem_powerset.mp hD'.1) (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
    · intro B hB
      have hd:Disjoint B C := disjoint_of_subset_left (mem_powerset.mp hB) disjoint_sdiff_self_left
      rw [card_union_of_disjoint hd,pow_add,mul_comm]
  rw [←hsum,←mul_sum,Finset.sum_powerset_neg_one_pow_card]
  by_cases he:C=Z
  · subst Z; simp
  · have hn:Z\C≠∅ := by
      intro hz
      exact he (Subset.antisymm h (sdiff_eq_empty_iff_subset.mp hz))
    simp [he,hn]

theorem inner_boolean (Z:Finset E)(g:Finset E→ℤ) :
    (∑ D∈Z.powerset,(-1:ℤ)^D.card*(∑ C∈D.powerset,g C)) =
      (-1:ℤ)^Z.card*g Z := by
  have hfilter (D:Finset E)(hD:D⊆Z):D.powerset=Z.powerset.filter (fun C=>C⊆D) := by
    ext C
    simp only [mem_powerset,mem_filter]
    exact ⟨fun h=>⟨h.trans hD,h⟩,fun h=>h.2⟩
  calc
    _ = ∑ D∈Z.powerset,∑ C∈Z.powerset, if C⊆D then (-1:ℤ)^D.card*g C else 0 := by
      apply sum_congr rfl
      intro D hD
      rw [hfilter D (mem_powerset.mp hD),sum_filter,mul_sum]
      apply sum_congr rfl
      intro C _
      by_cases h:C⊆D <;> simp [h]
    _ = ∑ C∈Z.powerset,((∑ D∈Z.powerset.filter (fun D=>C⊆D),(-1:ℤ)^D.card)*g C) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro C _
      rw [sum_filter,sum_mul]
      apply sum_congr rfl
      intro D _
      by_cases h:C⊆D <;> simp [h]
    _ = _ := by
      rw [sum_eq_single Z]
      · rw [interval_alt Z Z (Subset.rfl)]; simp
      · intro C hC hn
        rw [interval_alt C Z (mem_powerset.mp hC),ite_eq_right hn,zero_mul]
      · intro hn
        exact False.elim (hn (mem_powerset.mpr Subset.rfl))

end
end LWWReal
