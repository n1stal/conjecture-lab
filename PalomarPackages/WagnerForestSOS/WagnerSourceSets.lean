module
public import WagnerDerivative

@[expose] public section
namespace Wagner
open Finset MvPolynomial
variable {E:Type*} [Fintype E] [DecidableEq E]

def Ssets (cycle:Finset E→Prop) [DecidablePred cycle] (e f:E) : Finset (Finset E) :=
  (efAvoid e f).powerset.filter (fun S => ∃ C:Finset E, cycle C ∧ insert e (insert f S)⊆C)

def Asets (cycle:Finset E→Prop) [DecidablePred cycle] (e f:E)(S:Finset E) : Finset (Finset E) :=
  (efAvoid e f).powerset.filter (fun A => ∃ C:Finset E,aCycle cycle e f S A C)

noncomputable def aSetCycle (cycle:Finset E→Prop) (e f:E)(S A:Finset E) : Finset E := by
  classical
  exact if h:∃ C:Finset E,aCycle cycle e f S A C then Classical.choose h else ∅

theorem aSetCycle_spec (cycle:Finset E→Prop) (e f:E)(S A C:Finset E)
    (h:aCycle cycle e f S A C) :
    aSetCycle cycle e f S A = C := by
  classical
  have he : ∃ C:Finset E,aCycle cycle e f S A C := ⟨C,h⟩
  rw [aSetCycle,dite_eq_left he]
  have hh:=Classical.choose_spec he
  exact h.2.2.2.2.2 _ hh.2.2.1 hh.2.2.2.2.1

noncomputable def literalSOS (cycle:Finset E→Prop) [DecidablePred cycle] (e f:E)
    (c:Finset E→Finset E→ℤ) : MvPolynomial E ℤ :=
  ∑ S∈Ssets cycle e f,
    monomial (expo S) 1 *
    (∑ A∈Asets cycle e f S,
      monomial (expo (A\S)) (c S (aSetCycle cycle e f S A))) ^ 2

theorem inner_literal (cycle:Finset E→Prop) [DecidablePred cycle] (e f:E)
    (c:Finset E→Finset E→ℤ)(S:Finset E) :
    innerPoly cycle e f c S =
      ∑ A∈Asets cycle e f S,monomial (expo (A\S)) (c S (aSetCycle cycle e f S A)) := by
  classical
  unfold innerPoly Asets
  rw [sum_filter]
  apply sum_congr rfl; intro A _
  by_cases ha:∃ C:Finset E,aCycle cycle e f S A C
  · obtain ⟨C,hC⟩:=ha
    rw [ite_eq_left ⟨C,hC⟩,aSetCycle_spec cycle e f S A C hC]
    rw [sum_eq_single C]
    · simp [avalue,hC]
    · intro B _ hB
      have hn : ¬ aCycle cycle e f S A B := fun h=>hB ((aSetCycle_spec cycle e f S A B h).symm.trans (aSetCycle_spec cycle e f S A C hC))
      simp [avalue,hn]
    · simp
  · rw [ite_eq_right ha]
    exact sum_eq_zero fun C _=>by
      have hn : ¬ aCycle cycle e f S A C := fun h=>ha ⟨C,h⟩
      simp [avalue,hn]

theorem sos_source (cycle:Finset E→Prop) [DecidablePred cycle] (e f:E)
    (c:Finset E→Finset E→ℤ) :
    sosPoly cycle e f c=literalSOS cycle e f c := by
  classical
  unfold sosPoly literalSOS Ssets
  rw [sum_filter]
  apply sum_congr rfl; intro S _
  rw [inner_literal]
  by_cases hs:∃C:Finset E,cycle C ∧ insert e (insert f S)⊆C
  · rw [ite_eq_left hs]
  · rw [ite_eq_right hs]
    have ha : Asets cycle e f S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro A hm
      obtain ⟨C,hC⟩:∃C:Finset E,aCycle cycle e f S A C := (mem_filter.mp hm).2
      exact hs ⟨C,hC.2.2.1,hC.2.2.2.1⟩
    simp [ha]

#print axioms sos_source
end Wagner
