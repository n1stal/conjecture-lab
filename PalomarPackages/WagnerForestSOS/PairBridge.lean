module
public import PairWitness
public import WagnerPairCoeff

@[expose] public section
namespace Wagner
open Finset
open scoped BigOperators

theorem coeffR_fast (c:Finset (Fin 12)→Finset (Fin 12)→ℤ)(o d:ℕ)
    (ho:o<1024)(hd:d<1024)(hOD:Disjoint (maskSet o) (maskSet d)) :
    coeffR witnessCycle we wf c (maskSet o) (maskSet d) =
      ((rowTriples o d).map (tripleEval c)).sum := by
  rw [coeffR_pair_eq _ _ _ _ _ _ hOD (Finset.union_subset (mask_avoid o ho) (mask_avoid d hd))]
  unfold coeffR_pair
  rw [←maskSet_avoid,mask_sum_subsets,rowTriples_eval]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  rw [mask_sum_subsets]
  apply congrArg List.sum
  apply List.map_congr_left
  intro b hb
  have ha' := submask_1023_bound ha
  have hb' := submask_1023_bound hb
  have hab : a&&&b<1024 := Nat.and_lt_two_pow a (show b<2^10 from hb')
  have hor : a|||b<4096 := Nat.or_lt_two_pow (show a<2^12 by omega) (show b<2^12 by omega)
  have hod : o|||d<4096 := Nat.or_lt_two_pow (show o<2^12 by omega) (show d<2^12 by omega)
  have hiff : maskSet a∪maskSet b=maskSet o∪maskSet d ∧ maskSet d⊆maskSet a∩maskSet b ↔
      a|||b=o|||d ∧ d&&&(a&&&b)=d := by
    simp only [←maskSet_or,←maskSet_and,mask_subset_bits (show d<4096 by omega)]
    exact and_congr (⟨maskSet_inj hor hod,congrArg maskSet⟩) Iff.rfl
  by_cases h : a|||b=o|||d ∧ d&&&(a&&&b)=d
  · have hs : (a&&&b)^^^d<1024 := Nat.xor_lt_two_pow (show a&&&b<2^10 from hab) (show d<2^10 from hd)
    have hDS : maskSet d⊆maskSet (a&&&b) := (mask_subset_bits (show d<4096 by omega)).mpr h.2
    rw [ite_eq_left h,ite_eq_left (hiff.mpr h),←maskSet_and,←mask_xor_diff _ _ hDS]
    unfold totalValue
    rw [sum_avalue_fast _ _ _ ha' hs,sum_avalue_fast _ _ _ hb' hs]
  · rw [ite_eq_right h,ite_eq_right (fun hn=>h (hiff.mp hn))]

#print axioms coeffR_fast
end Wagner
