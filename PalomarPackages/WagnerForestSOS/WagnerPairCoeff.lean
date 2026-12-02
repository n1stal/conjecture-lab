module
public import WagnerSOSCoeff

@[expose] public section
namespace Wagner
open Finset MvPolynomial
variable {E:Type*} [Fintype E] [DecidableEq E]

omit [Fintype E] in
theorem original_expo_iff {S A B O D:Finset E}(ha:S⊆A)(hb:S⊆B)(hOD:Disjoint O D) :
    expo S+expo (A\S)+expo (B\S)=expOD O D ↔
      A∪B=O∪D ∧ D⊆A∩B ∧ S=(A∩B)\D := by
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · ext x
      have he := DFunLike.congr_fun h x
      simp only [expOD,Finsupp.add_apply,expo_apply,mem_sdiff] at he
      have hA:x∈S→x∈A := fun hx=>ha hx
      have hB:x∈S→x∈B := fun hx=>hb hx
      have hD:x∈O→x∉D := fun hx=>Finset.disjoint_left.mp hOD hx
      simp only [mem_union]
      by_cases hs:x∈S <;> by_cases hA':x∈A <;> by_cases hB':x∈B <;>
        by_cases ho:x∈O <;> by_cases hd:x∈D <;> simp_all
    · intro x hx
      have he := DFunLike.congr_fun h x
      simp only [expOD,Finsupp.add_apply,expo_apply,mem_sdiff] at he
      have hA:x∈S→x∈A := fun hx=>ha hx
      have hB:x∈S→x∈B := fun hx=>hb hx
      have hD:x∉O := fun h=>Finset.disjoint_left.mp hOD h hx
      simp only [mem_inter]
      by_cases hs:x∈S <;> by_cases hA':x∈A <;> by_cases hB':x∈B <;> simp_all
    · ext x
      have he := DFunLike.congr_fun h x
      simp only [expOD,Finsupp.add_apply,expo_apply,mem_sdiff] at he
      have hA:x∈S→x∈A := fun hx=>ha hx
      have hB:x∈S→x∈B := fun hx=>hb hx
      have hD:x∈O→x∉D := fun hx=>Finset.disjoint_left.mp hOD hx
      simp only [mem_sdiff,mem_inter]
      by_cases hs:x∈S <;> by_cases hA':x∈A <;> by_cases hB':x∈B <;>
        by_cases ho:x∈O <;> by_cases hd:x∈D <;> simp_all
  · rintro ⟨hu,hd,rfl⟩
    ext x
    have hu' := Finset.ext_iff.mp hu x
    have hd' : x∈D→x∈A∩B := fun hx=>hd hx
    have hD:x∈O→x∉D := fun hx=>Finset.disjoint_left.mp hOD hx
    simp only [mem_union,mem_inter] at hu' hd'
    simp only [expOD,Finsupp.add_apply,expo_apply,mem_sdiff,mem_inter]
    by_cases hA':x∈A <;> by_cases hB':x∈B <;> by_cases ho:x∈O <;>
      by_cases hd'':x∈D <;> simp_all

def totalValue (cycle:Finset E→Prop) [DecidablePred cycle] (e f:E)
    (c:Finset E→Finset E→ℤ)(S A:Finset E) : ℤ :=
  ∑ C:Finset E,avalue cycle e f c S A C

theorem totalValue_zero (cycle:Finset E→Prop) [DecidablePred cycle] (e f:E)
    (c:Finset E→Finset E→ℤ){S A:Finset E}(hS:S⊆efAvoid e f)(ha:¬S⊆A) :
    totalValue cycle e f c S A=0 := by
  unfold totalValue
  exact sum_eq_zero fun C _=>avalue_zero_of_not_subset cycle e f c C hS ha

def coeffR_pair (cycle:Finset E→Prop) [DecidablePred cycle] (e f:E)
    (c:Finset E→Finset E→ℤ)(O D:Finset E) : ℤ :=
  ∑ A∈(efAvoid e f).powerset, ∑ B∈(efAvoid e f).powerset,
    if A∪B=O∪D ∧ D⊆A∩B then
      totalValue cycle e f c ((A∩B)\D) A *
      totalValue cycle e f c ((A∩B)\D) B else 0

theorem coeffR_pair_eq (cycle:Finset E→Prop) [DecidablePred cycle] (e f:E)
    (c:Finset E→Finset E→ℤ)(O D:Finset E)
    (hOD:Disjoint O D)(hs:O∪D⊆efAvoid e f) :
    coeffR cycle e f c O D = coeffR_pair cycle e f c O D := by
  classical
  rw [←coeffR_eq cycle e f c O D hOD hs]
  let U := efAvoid e f
  let val := totalValue cycle e f c
  have hi (S:Finset E) :
      innerPoly cycle e f c S =
      ∑ A∈U.powerset,monomial (expo (A\S)) (val S A) := by
    simp [innerPoly,val,totalValue,U,map_sum]
  let F := fun (S A B:Finset E) =>
      if expo S+expo (A\S)+expo (B\S)=expOD O D then val S A*val S B else 0
  have hsum :
      (sosPoly cycle e f c).coeff (expOD O D) =
      ∑ S∈U.powerset,∑ B∈U.powerset,∑ A∈U.powerset,F S A B := by
    simp_rw [sosPoly,hi]
    simp only [pow_two,mul_sum,sum_mul,coeff_sum,monomial_mul_monomial,one_mul,coeff_monomial,F,←add_assoc]
    rfl
  rw [hsum]
  unfold coeffR_pair
  change (∑ S∈U.powerset,∑ B∈U.powerset,∑ A∈U.powerset,F S A B)=_
  rw [sum_comm]
  simp_rw [@sum_comm _ _ _ _ U.powerset U.powerset (fun S A=>F S A _)]
  -- after commuting S with A move B outside, then swap B,A
  rw [sum_comm]
  apply sum_congr rfl
  intro A hA
  apply sum_congr rfl
  intro B hB
  let P := A∪B=O∪D ∧ D⊆A∩B
  let T := (A∩B)\D
  have ht:T∈U.powerset := mem_powerset.mpr
    (sdiff_subset.trans (inter_subset_left.trans (mem_powerset.mp hA)))
  have hta:T⊆A := sdiff_subset.trans inter_subset_left
  have htb:T⊆B := sdiff_subset.trans inter_subset_right
  have hterm (S:Finset E)(hS:S∈U.powerset):
      F S A B = if P ∧ S=T then val S A*val S B else 0 := by
    by_cases ha:S⊆A
    · by_cases hb:S⊆B
      · simp [F,P,T,original_expo_iff ha hb hOD,and_assoc]
      · simp [F,val,totalValue_zero cycle e f c (mem_powerset.mp hS) hb]
    · simp [F,val,totalValue_zero cycle e f c (mem_powerset.mp hS) ha]
  calc
    _ = ∑ S∈U.powerset,if P ∧ S=T then val S A*val S B else 0 := sum_congr rfl hterm
    _ = _ := by
      by_cases hp:P
      · rw [sum_eq_single T]
        · simp [P,T,hp,val]
        · intro S _ hne; simp [hne]
        · exact fun hn=>False.elim (hn ht)
      · have hp' : ¬(A∪B=O∪D ∧ D⊆A∩B) := hp
        simp only [hp, false_and, ite_false, sum_const_zero, hp']

#print axioms coeffR_pair_eq
end Wagner
