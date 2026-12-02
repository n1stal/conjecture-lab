module
public import WitnessCoeffs

@[expose] public section
namespace Wagner
open Finset
open scoped BigOperators

abbrev CyclePair := ℕ×ℕ
abbrev SignTriple := ℕ×ℕ×ℕ

def validMasks : List CyclePair :=
  (submasks 12 1023).filterMap (fun a => (cycleFast a 0).map fun j=>(a,j))

def pairTerm (o d:ℕ)(v w:CyclePair) : Option SignTriple :=
  let a:=v.1
  let b:=w.1
  if a|||b=o|||d ∧ d&&&(a&&&b)=d then
    let s:=(a&&&b)^^^d
    if s&&&v.2=s ∧ s&&&w.2=s then some (s,v.2,w.2) else none
  else none

def rowTriples (o d:ℕ) : List SignTriple :=
  validMasks.flatMap fun v=>validMasks.filterMap (pairTerm o d v)

def tripleEval (c:Finset (Fin 12)→Finset (Fin 12)→ℤ) (t:SignTriple) : ℤ :=
  c (maskSet t.1) (maskSet t.2.1) * c (maskSet t.1) (maskSet t.2.2)

theorem cycleFast_eq_zero_filter (a s:ℕ)(hs:s<1024) :
    cycleFast a s = (cycleFast a 0).filter (fun j=>s&&&j==s) := by
  have h (j:ℕ) : (s|||3072)&&&j=s|||3072 ↔ 3072&&&j=3072 ∧ s&&&j=s := by
    rw [←mask_subset_bits (Nat.or_lt_two_pow (show s<2^12 by omega) (by decide)),
        ←mask_subset_bits (show 3072<4096 by decide),←mask_subset_bits (show s<4096 by omega),
        maskSet_or,Finset.union_subset_iff]
    exact and_comm
  unfold cycleFast
  split
  next j he =>
    have h0 : (0:ℕ)|||3072=3072 := by decide
    rw [h0]
    simp only [h]
    by_cases hz:3072&&&j=3072 <;> by_cases hs':s&&&j=s <;> simp [hz,hs',Option.filter]
  next => rfl

theorem sum_filterMap_option {α β:Type*}(L:List α)(f:α→Option β)(g:β→ℤ) :
    ((L.filterMap f).map g).sum =
      (L.map fun a=>(f a).elim 0 g).sum := by
  induction L with
  | nil => rfl
  | cons a as ih =>
    simp only [List.filterMap_cons,List.map_cons,List.sum_cons]
    cases f a <;> simp [ih]

theorem sum_flatMap_int {α β:Type*}(L:List α)(f:α→List β)(g:β→ℤ) :
    ((L.flatMap f).map g).sum = (L.map fun a=>((f a).map g).sum).sum := by
  induction L with
  | nil => rfl
  | cons a as ih => simp [List.flatMap_cons,ih,List.sum_append]

theorem validMasks_sum (g:CyclePair→ℤ) :
    (validMasks.map g).sum =
      ((submasks 12 1023).map fun a=>(cycleFast a 0).elim 0 (fun j=>g (a,j))).sum := by
  rw [validMasks,sum_filterMap_option]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  cases cycleFast a 0 <;> rfl

theorem submask_1023_bound {a:ℕ}(ha:a∈submasks 12 1023) : a<1024 := by
  change a<2^10
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  by_cases h:i<12
  · have hb := (submask_bits 12 1023 a).mp ha
    cases htest:a.testBit i
    · rfl
    · have hn:=hb.2 i h htest
      have hf:=Nat.testBit_lt_two_pow (i:=i)
        (lt_of_lt_of_le (show 1023<2^10 by decide) (Nat.pow_le_pow_right (by decide) hi))
      rw [hf] at hn
      contradiction
  · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (submask_bound 12 1023 a ha)
      (Nat.pow_le_pow_right (by decide) (by omega)))

theorem pairTerm_eval_eq (c:Finset (Fin 12)→Finset (Fin 12)→ℤ)
    (o d a b:ℕ)(_ha:a<1024)(hb:b<1024) :
    ((cycleFast a 0).elim 0 fun j=>(cycleFast b 0).elim 0 fun k=>
        (pairTerm o d (a,j) (b,k)).elim 0 (tripleEval c)) =
      if a|||b=o|||d ∧ d&&&(a&&&b)=d then
        maskSign c a ((a&&&b)^^^d) * maskSign c b ((a&&&b)^^^d) else 0 := by
  by_cases h:a|||b=o|||d ∧ d&&&(a&&&b)=d
  · have hAB : a&&&b<1024 := Nat.and_lt_two_pow a (show b<2^10 from hb)
    have hd : d<1024 := by
      have hh : d&&&(a&&&b)<1024 := Nat.and_lt_two_pow d (show a&&&b<2^10 from hAB)
      rwa [h.2] at hh
    have hs : (a&&&b)^^^d<1024 := Nat.xor_lt_two_pow (show a&&&b<2^10 from hAB) (show d<2^10 from hd)
    rw [ite_eq_left h]
    unfold maskSign
    rw [cycleFast_eq_zero_filter _ _ hs,cycleFast_eq_zero_filter _ _ hs]
    cases hj:cycleFast a 0 <;> cases hk:cycleFast b 0
    · rfl
    · simp [Option.filter]
    · simp [Option.filter]
    · rename_i j k
      by_cases hj':((a&&&b)^^^d)&&&j=(a&&&b)^^^d <;>
        by_cases hk':((a&&&b)^^^d)&&&k=(a&&&b)^^^d <;>
        simp [pairTerm,h,tripleEval,Option.filter,hj',hk']
  · rw [ite_eq_right h]
    cases cycleFast a 0 <;> cases cycleFast b 0 <;> simp [pairTerm,h]

theorem rowTriples_eval (c:Finset (Fin 12)→Finset (Fin 12)→ℤ)(o d:ℕ) :
    ((rowTriples o d).map (tripleEval c)).sum =
      ((submasks 12 1023).map fun a=>
        ((submasks 12 1023).map fun b=>
          if a|||b=o|||d ∧ d&&&(a&&&b)=d then
            maskSign c a ((a&&&b)^^^d)*maskSign c b ((a&&&b)^^^d) else 0).sum).sum := by
  rw [rowTriples,sum_flatMap_int]
  simp_rw [sum_filterMap_option]
  rw [validMasks_sum]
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
    rw [←pairTerm_eval_eq c o d a b (submask_1023_bound ha) (submask_1023_bound hb),h]
    rfl
  | some j =>
    simp only [Option.elim]
    rw [validMasks_sum]
    apply congrArg List.sum
    apply List.map_congr_left
    intro b hb
    rw [←pairTerm_eval_eq c o d a b (submask_1023_bound ha) (submask_1023_bound hb),h]
    rfl

end Wagner
