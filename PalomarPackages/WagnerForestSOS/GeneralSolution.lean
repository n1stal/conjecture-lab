module
public import GeneralLinear
public import GeneralPairSOS
public import WagnerSourceSets
public import Solution

@[expose] public section
namespace Wagner
open Finset MvPolynomial
open scoped BigOperators

variable {E:Type*}[Fintype E][DecidableEq E] {R:Type*}[CommRing R]

noncomputable def fullForestPolyR (cycle:Finset E→Prop)[DecidablePred cycle] : MvPolynomial E R :=
  ∑ A∈(univ:Finset E).powerset,
    monomial (expo A) (if forest cycle A then (1:R) else 0)

theorem fullForestPolyR_map (cycle:Finset E→Prop)[DecidablePred cycle] :
    fullForestPolyR (R:=R) cycle=map (Int.castRingHom R) (fullForestPoly cycle) := by
  classical
  simp only [fullForestPolyR,fullForestPoly,map_sum,map_monomial,fval]
  apply sum_congr rfl
  intro A _
  split <;> simp

noncomputable def generalRayleigh (cycle:Finset E→Prop)[DecidablePred cycle](e f:E) : MvPolynomial E R :=
  pderiv e (fullForestPolyR cycle)*pderiv f (fullForestPolyR cycle)-
    fullForestPolyR cycle*pderiv e (pderiv f (fullForestPolyR cycle))

theorem generalRayleigh_map (cycle:Finset E→Prop)[DecidablePred cycle](e f:E) :
    generalRayleigh (R:=R) cycle e f =
      map (Int.castRingHom R)
        (pderiv e (fullForestPoly cycle)*pderiv f (fullForestPoly cycle) -
        fullForestPoly cycle*pderiv e (pderiv f (fullForestPoly cycle))) := by
  simp [generalRayleigh,fullForestPolyR_map,pderiv_map,map_mul,map_sub]

theorem cycleInner_literal (cycle:Finset E→Prop)[DecidablePred cycle](e f:E)
    (c:Finset E→Finset E→R)(S:Finset E) :
    cycleInner cycle e f c S =
      ∑ A∈Asets cycle e f S,monomial (expo (A\S)) (c S (aSetCycle cycle e f S A)) := by
  classical
  unfold cycleInner Asets
  rw [sum_filter]
  apply sum_congr rfl
  intro A _
  by_cases ha:∃ C:Finset E,aCycle cycle e f S A C
  · obtain ⟨C,hC⟩:=ha
    rw [ite_eq_left ⟨C,hC⟩,aSetCycle_spec cycle e f S A C hC,sum_eq_single C]
    · simp [hC]
    · intro B _ hn
      have hn' : ¬aCycle cycle e f S A B := fun h=>hn ((aSetCycle_spec cycle e f S A B h).symm.trans
          (aSetCycle_spec cycle e f S A C hC))
      simp [hn']
    · simp
  · rw [ite_eq_right ha]
    exact sum_eq_zero fun C _=>by
      have hn:¬aCycle cycle e f S A C:=fun h=>ha ⟨C,h⟩
      simp [hn]

noncomputable def literalRepeatedCycleSOS (cycle:Finset E→Prop)[DecidablePred cycle](e f:E)
    {m:ℕ}(c:Fin m→Finset E→Finset E→R) : MvPolynomial E R :=
  ∑ S∈Ssets cycle e f,∑ j:Fin m,
    monomial (expo S) (1:R)*
      (∑ A∈Asets cycle e f S,monomial (expo (A\S)) (c j S (aSetCycle cycle e f S A)))^2

theorem repeatedCycleSOS_literal (cycle:Finset E→Prop)[DecidablePred cycle](e f:E)
    {m:ℕ}(c:Fin m→Finset E→Finset E→R) :
    repeatedCycleSOS cycle e f c=literalRepeatedCycleSOS cycle e f c := by
  classical
  unfold repeatedCycleSOS literalRepeatedCycleSOS Ssets
  rw [sum_filter]
  apply sum_congr rfl
  intro S _
  simp_rw [cycleInner_literal]
  by_cases hS:∃C:Finset E,cycle C ∧ insert e (insert f S)⊆C
  · rw [ite_eq_left hS]
  · rw [ite_eq_right hS]
    have ha:Asets cycle e f S=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro A hm
      obtain ⟨C,hC⟩:∃C:Finset E,aCycle cycle e f S A C := (mem_filter.mp hm).2
      exact hS ⟨C,hC.2.2.1,hC.2.2.2.1⟩
    simp [ha]

variable [CharZero R]

theorem mobius_no_arbitrary_cycle_pair_weights
    (g:Finset (Fin 12)→Finset (Fin 12)→Finset (Fin 12)→R) :
    generalRayleigh witnessActualCycle we wf ≠ cyclePairPoly witnessActualCycle we wf g := by
  rw [generalRayleigh_map]
  exact mobius_no_cycle_pair_representation g

theorem mobius_no_repeated_cycle_sos {m:ℕ}
    (c:Fin m→Finset (Fin 12)→Finset (Fin 12)→R) :
    generalRayleigh witnessActualCycle we wf ≠ literalRepeatedCycleSOS witnessActualCycle we wf c := by
  rw [←repeatedCycleSOS_literal,←repeatedCycleSOS_pair]
  exact mobius_no_arbitrary_cycle_pair_weights _

#print axioms mobius_no_arbitrary_cycle_pair_weights
#print axioms mobius_no_repeated_cycle_sos
#print axioms wagner_2012_conjecture13_false
end Wagner
