module
public import LERWitness
@[expose] public section
open Finset
namespace LER
set_option linter.unusedSectionVars false
section
variable {V:Type*} [PartialOrder V] [DecidableEq V] [DecidableRel ((·≤·):V→V→Prop)]
lemma exists_minimal_mem (S:Finset V) (hS:S.Nonempty) :
    ∃ v∈S,∀ u∈S,u≤v→u=v := by
  induction S using Finset.induction_on with
  | empty=>simp at hS
  | @insert a S ha ih=>
    by_cases he:S.Nonempty
    · obtain ⟨v,hv,hmin⟩:=ih he
      by_cases hh:a≤v
      · refine ⟨a,mem_insert_self _ _,?_⟩
        intro u hu hu'
        rcases mem_insert.mp hu with rfl|hu
        · rfl
        · have heu:=hmin u hu (le_trans hu' hh)
          subst u
          exact le_antisymm hu' hh
      · refine ⟨v,mem_insert_of_mem hv,?_⟩
        intro u hu hu'
        rcases mem_insert.mp hu with rfl|hu
        · contradiction
        · exact hmin u hu hu'
    · have he':S=∅:=not_nonempty_iff_eq_empty.mp he
      subst S
      exact ⟨a,mem_insert_self _ _,by simp⟩
lemma extensions_nonempty (S:Finset V) : (extensions S).Nonempty := by
  classical
  induction h:S.card using Nat.strong_induction_on generalizing S with
  | ind n ih=>
    by_cases hS:S.Nonempty
    · obtain ⟨v,hv,hmin⟩:=exists_minimal_mem S hS
      have he:(S.erase v).card<n:=by rw [card_erase_of_mem hv,←h]; have := card_pos.mpr hS; omega
      obtain ⟨l,hl⟩:=ih _ he _ rfl
      have hp:[]++l∈extensions (S.erase v):=by simpa using hl
      have hn:v∉S.erase v:=notMem_erase _ _
      have hlow:∀ u∈l,¬u≤v:=by
        intro u hu hle
        have hh:=mem_erase.mp ((ext_mem hl).mp hu)
        exact hh.1 (hmin u hh.2 hle)
      have hnew:=insert_from_split hn hp (by simp) hlow
      rw [insert_erase hv] at hnew
      exact ⟨v::l,by simpa using hnew⟩
    · have he':S=∅:=not_nonempty_iff_eq_empty.mp hS
      subst S
      exact ⟨[],(mem_extensions _ _).mpr (by simp)⟩
lemma extensionCount_pos (S:Finset V) : 0<extensionCount S := Finset.card_pos.mpr (extensions_nonempty S)
end
universe u
/-- Exact minimum-size assertion: no finite poset on fewer than c+1 points
realizes the relative ratio (c+1)/c. The explicit chain-plus-isolate
construction achieves it for every positive c. -/
theorem sharp_core (c:ℕ) (hc:0<c) :
    (∀ (V:Type u) [_hF:Fintype V] [_hP:PartialOrder V] [_hE:DecidableEq V]
      [_hR:DecidableRel (fun a b:V=>a≤b)] (v:V),
      c * extensionCount (univ:Finset V) =
      (c+1) * extensionCount ((univ:Finset V).erase v) → c+1≤Fintype.card V) ∧
    (∃ (V:Type) (hF:Fintype V) (hP:PartialOrder V) (hE:DecidableEq V)
      (hR:DecidableRel (fun a b:V=>@LE.le V hP.toLE a b)) (v:V),
      @Fintype.card V hF=c+1 ∧
      @extensionCount V hP hE hR (@Finset.univ V hF)=c+1 ∧
      @extensionCount V hP hE hR (@Finset.erase V hE (@Finset.univ V hF) v)=c) := by
  constructor
  · intro V hF hP hE hR v h
    exact sharp_lower v c (extensionCount_pos _) h
  · obtain ⟨v,hcard,hfull,hdel⟩:=sharp_witness c hc
    exact ⟨W c,inferInstance,wOrder c,inferInstance,wDecLE c,v,hcard,hfull,hdel⟩
#print axioms sharp_core
end LER
