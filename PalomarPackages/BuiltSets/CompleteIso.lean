module
public import Boolean
@[expose] public section
open Finset
namespace BuiltSets

/-- Literal Definition 3.1 on the Boolean lattice: every element of the
greedy chain from F to S is F or the union of F with a building member
contained in S. All flats are subsets and closure is the identity. -/
def CompleteBooleanDirect {n:ℕ} (G:Finset (Finset (Fin n))):Prop :=
  ∃ e:Fin n≃Fin n, ∀ S∈G,∀ F:Finset (Fin n),F⊆S→∀ k:Fin (n+1),
    let T:=F ∪ ((S\F).filter (fun a=>(e a).val<k.val))
    T=F ∨ ∃H∈G,H⊆S ∧ T=F∪H

theorem complete_boolean_iff_direct {n:ℕ} (G:Finset (Finset (Fin n))) :
    CompleteBoolean G ↔ CompleteBooleanDirect G :=by
  constructor
  · rintro ⟨e,he⟩
    refine ⟨e,fun S hS F hFS k=>?_⟩
    dsimp
    let H:=S.filter (fun a=>(e a).val<k.val)
    have hEq:F ∪ ((S\F).filter (fun a=>(e a).val<k.val))=F∪H:=by
      ext x
      simp only [mem_union,mem_filter,mem_sdiff,H]
      tauto
    rw [hEq]
    by_cases hN:H.Nonempty
    · exact Or.inr ⟨H,he S hS k hN,filter_subset _ _,rfl⟩
    · have h0:H=∅:=not_nonempty_iff_eq_empty.mp hN
      exact Or.inl (by rw [h0,union_empty])
  · rintro ⟨e,he⟩
    refine ⟨e,fun S hS k hN=>?_⟩
    have hh:=he S hS ∅ (empty_subset _) k
    simp only [sdiff_empty,empty_union] at hh
    rcases hh with h|⟨H,hH,hsub,hEq⟩
    · exact (hN.ne_empty h).elim
    · rwa [hEq]

#print axioms complete_boolean_iff_direct
end BuiltSets
