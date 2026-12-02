module
public import GeneralPairPoly
public import PairBridge

@[expose] public section
namespace Wagner
open Finset
open scoped BigOperators
variable {R:Type*}[CommRing R]

def generalTripleEval (g:Finset (Fin 12)→Finset (Fin 12)→Finset (Fin 12)→R)
    (t:SignTriple):R := g (maskSet t.1) (maskSet t.2.1) (maskSet t.2.2)

def generalFastPair (g:Finset (Fin 12)→Finset (Fin 12)→Finset (Fin 12)→R)
    (a b s:ℕ):R :=
  (cycleFast a s).elim 0 fun j=>(cycleFast b s).elim 0 fun k=>g (maskSet s) (maskSet j) (maskSet k)

theorem pairValue_fast (g:Finset (Fin 12)→Finset (Fin 12)→Finset (Fin 12)→R)
    (a b s:ℕ)(ha:a<1024)(hb:b<1024)(hs:s<1024) :
    cyclePairValue witnessCycle we wf g (maskSet s) (maskSet a) (maskSet b)=generalFastPair g a b s := by
  unfold cyclePairValue generalFastPair
  have hA (C:Finset (Fin 12)) := cycle_fast_iff a s ha hs C
  have hB (C:Finset (Fin 12)) := cycle_fast_iff b s hb hs C
  cases hca:cycleFast a s with
  | none =>
    apply sum_eq_zero
    intro C _
    have hn:¬aCycle witnessCycle we wf (maskSet s) (maskSet a) C := by rw [hA C,hca]; simp
    simp [hn]
  | some j =>
    cases hcb:cycleFast b s with
    | none =>
      apply sum_eq_zero
      intro C _
      apply sum_eq_zero
      intro D _
      have hn:¬aCycle witnessCycle we wf (maskSet s) (maskSet b) D := by rw [hB D,hcb]; simp
      simp [hn]
    | some k =>
      have hj:aCycle witnessCycle we wf (maskSet s) (maskSet a) (maskSet j) := (hA _).mpr ⟨j,hca,rfl⟩
      have hk:aCycle witnessCycle we wf (maskSet s) (maskSet b) (maskSet k) := (hB _).mpr ⟨k,hcb,rfl⟩
      rw [sum_eq_single (maskSet j)]
      · rw [sum_eq_single (maskSet k)]
        · simp [hj,hk]
        · intro C _ hn
          have hnot:¬aCycle witnessCycle we wf (maskSet s) (maskSet b) C := by
            rw [hB C,hcb]
            rintro ⟨z,hz,hz'⟩
            simp only [Option.some.injEq] at hz
            subst z; exact hn hz'.symm
          simp [hnot]
        · simp
      · intro C _ hn
        have hnot:¬aCycle witnessCycle we wf (maskSet s) (maskSet a) C := by
          rw [hA C,hca]
          rintro ⟨z,hz,hz'⟩
          simp only [Option.some.injEq] at hz
          subst z; exact hn hz'.symm
        simp [hnot]
      · simp

theorem sum_filterMap_general {α β M:Type*}[AddCommMonoid M](L:List α)(f:α→Option β)(g:β→M) :
    ((L.filterMap f).map g).sum =
      (L.map fun a=>(f a).elim 0 g).sum := by
  induction L with
  | nil => rfl
  | cons a as ih =>
    simp only [List.filterMap_cons,List.map_cons,List.sum_cons]
    cases f a <;> simp [ih]

theorem sum_flatMap_general {α β M:Type*}[AddCommMonoid M](L:List α)(f:α→List β)(g:β→M) :
    ((L.flatMap f).map g).sum = (L.map fun a=>((f a).map g).sum).sum := by
  induction L with
  | nil => rfl
  | cons a as ih => simp [List.flatMap_cons,ih,List.sum_append]

theorem validMasks_sum_general {M:Type*}[AddCommMonoid M](g:CyclePair→M) :
    (validMasks.map g).sum =
      ((submasks 12 1023).map fun a=>(cycleFast a 0).elim 0 (fun j=>g (a,j))).sum := by
  rw [validMasks,sum_filterMap_general]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  cases cycleFast a 0 <;> rfl

theorem pairTerm_eval_general (g:Finset (Fin 12)→Finset (Fin 12)→Finset (Fin 12)→R)
    (o d a b:ℕ)(_ha:a<1024)(hb:b<1024) :
    ((cycleFast a 0).elim 0 fun j=>(cycleFast b 0).elim 0 fun k=>
        (pairTerm o d (a,j) (b,k)).elim 0 (generalTripleEval g)) =
      if a|||b=o|||d ∧ d&&&(a&&&b)=d then generalFastPair g a b ((a&&&b)^^^d) else 0 := by
  by_cases h:a|||b=o|||d ∧ d&&&(a&&&b)=d
  · have hAB : a&&&b<1024 := Nat.and_lt_two_pow a (show b<2^10 from hb)
    have hd : d<1024 := by
      have hh : d&&&(a&&&b)<1024 := Nat.and_lt_two_pow d (show a&&&b<2^10 from hAB)
      rwa [h.2] at hh
    have hs : (a&&&b)^^^d<1024 := Nat.xor_lt_two_pow (show a&&&b<2^10 from hAB) (show d<2^10 from hd)
    rw [ite_eq_left h]
    unfold generalFastPair
    rw [cycleFast_eq_zero_filter _ _ hs,cycleFast_eq_zero_filter _ _ hs]
    cases hj:cycleFast a 0 <;> cases hk:cycleFast b 0
    · rfl
    · rfl
    · simp [Option.filter]; split <;> rfl
    · rename_i j k
      by_cases hj':((a&&&b)^^^d)&&&j=(a&&&b)^^^d <;>
        by_cases hk':((a&&&b)^^^d)&&&k=(a&&&b)^^^d <;>
        simp [pairTerm,h,generalTripleEval,Option.filter,hj',hk']
  · rw [ite_eq_right h]
    cases cycleFast a 0 <;> cases cycleFast b 0 <;> simp [pairTerm,h]

theorem rowTriples_eval_general (g:Finset (Fin 12)→Finset (Fin 12)→Finset (Fin 12)→R)(o d:ℕ) :
    ((rowTriples o d).map (generalTripleEval g)).sum =
      ((submasks 12 1023).map fun a=>
        ((submasks 12 1023).map fun b=>
          if a|||b=o|||d ∧ d&&&(a&&&b)=d then generalFastPair g a b ((a&&&b)^^^d) else 0).sum).sum := by
  rw [rowTriples,sum_flatMap_general]
  simp_rw [sum_filterMap_general]
  rw [validMasks_sum_general]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  cases h:cycleFast a 0 with
  | none =>
    simp only [Option.elim]
    symm
    apply List.sum_eq_zero
    intro v hv
    obtain ⟨b,hb,rfl⟩:=List.mem_map.mp hv
    rw [←pairTerm_eval_general g o d a b (submask_1023_bound ha) (submask_1023_bound hb),h]
    rfl
  | some j =>
    simp only [Option.elim]
    rw [validMasks_sum_general]
    apply congrArg List.sum
    apply List.map_congr_left
    intro b hb
    rw [←pairTerm_eval_general g o d a b (submask_1023_bound ha) (submask_1023_bound hb),h]
    rfl

theorem coeffCyclePair_fast (g:Finset (Fin 12)→Finset (Fin 12)→Finset (Fin 12)→R)(o d:ℕ)
    (ho:o<1024)(hd:d<1024)(hOD:Disjoint (maskSet o) (maskSet d)) :
    (cyclePairPoly witnessCycle we wf g).coeff (expOD (maskSet o) (maskSet d)) =
      ((rowTriples o d).map (generalTripleEval g)).sum := by
  rw [coeffCyclePair_eq _ _ _ _ _ _ hOD]
  unfold coeffCyclePair
  rw [←maskSet_avoid,mask_sum_subsets,rowTriples_eval_general]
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
    exact pairValue_fast g a b _ ha' hb' hs
  · rw [ite_eq_right h,ite_eq_right (fun hn=>h (hiff.mp hn))]

#print axioms coeffCyclePair_fast
end Wagner
