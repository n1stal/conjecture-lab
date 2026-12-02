module
public import WagnerPairCoeff
public import WagnerDerivative

@[expose] public section
namespace Wagner
open Finset MvPolynomial
open scoped BigOperators
variable {E:Type*}[Fintype E][DecidableEq E] {R:Type*}[CommRing R]

/-- Allow completely arbitrary coefficients depending on S and both unique cycles.
No rank-one, symmetry, sign, positivity or Gram condition is imposed. -/
def cyclePairValue (cycle:Finset E→Prop)[DecidablePred cycle](e f:E)
    (g:Finset E→Finset E→Finset E→R)(S A B:Finset E) : R :=
  ∑ C:Finset E,∑ C':Finset E,
    if aCycle cycle e f S A C ∧ aCycle cycle e f S B C' then g S C C' else 0

noncomputable def cyclePairPoly (cycle:Finset E→Prop)[DecidablePred cycle](e f:E)
    (g:Finset E→Finset E→Finset E→R) : MvPolynomial E R :=
  ∑ A∈(efAvoid e f).powerset,∑ B∈(efAvoid e f).powerset,∑ S∈(efAvoid e f).powerset,
    monomial (expo S+expo (A\S)+expo (B\S)) (cyclePairValue cycle e f g S A B)

theorem pairValue_zero_left (cycle:Finset E→Prop)[DecidablePred cycle](e f:E)
    (g:Finset E→Finset E→Finset E→R){S A B:Finset E}(hS:S⊆efAvoid e f)(hA:¬S⊆A) :
    cyclePairValue cycle e f g S A B=0 := by
  unfold cyclePairValue
  apply sum_eq_zero
  intro C _
  apply sum_eq_zero
  intro C' _
  have h:¬aCycle cycle e f S A C := fun hc=>hA (aCycle_subset cycle e f hS hc)
  simp [h]

theorem pairValue_zero_right (cycle:Finset E→Prop)[DecidablePred cycle](e f:E)
    (g:Finset E→Finset E→Finset E→R){S A B:Finset E}(hS:S⊆efAvoid e f)(hB:¬S⊆B) :
    cyclePairValue cycle e f g S A B=0 := by
  unfold cyclePairValue
  apply sum_eq_zero
  intro C _
  apply sum_eq_zero
  intro C' _
  have h:¬aCycle cycle e f S B C' := fun hc=>hB (aCycle_subset cycle e f hS hc)
  simp [h]

def coeffCyclePair (cycle:Finset E→Prop)[DecidablePred cycle](e f:E)
    (g:Finset E→Finset E→Finset E→R)(O D:Finset E) : R :=
  ∑ A∈(efAvoid e f).powerset,∑ B∈(efAvoid e f).powerset,
    if A∪B=O∪D ∧ D⊆A∩B then cyclePairValue cycle e f g ((A∩B)\D) A B else 0

theorem coeffCyclePair_eq (cycle:Finset E→Prop)[DecidablePred cycle](e f:E)
    (g:Finset E→Finset E→Finset E→R)(O D:Finset E)(hOD:Disjoint O D) :
    (cyclePairPoly cycle e f g).coeff (expOD O D)=coeffCyclePair cycle e f g O D := by
  classical
  let U:=efAvoid e f
  let val:=cyclePairValue cycle e f g
  simp only [cyclePairPoly,coeffCyclePair,coeff_sum,coeff_monomial]
  apply sum_congr rfl
  intro A hA
  apply sum_congr rfl
  intro B hB
  let P:=A∪B=O∪D ∧ D⊆A∩B
  let T:=(A∩B)\D
  have ht:T∈U.powerset := mem_powerset.mpr
    (sdiff_subset.trans (inter_subset_left.trans (mem_powerset.mp hA)))
  have hterm (S:Finset E)(hS:S∈U.powerset) :
      (if expo S+expo (A\S)+expo (B\S)=expOD O D then val S A B else 0)=
        if P ∧ S=T then val S A B else 0 := by
    by_cases ha:S⊆A
    · by_cases hb:S⊆B
      · simp [P,T,original_expo_iff ha hb hOD,and_assoc]
      · simp [val,pairValue_zero_right cycle e f g (mem_powerset.mp hS) hb]
    · simp [val,pairValue_zero_left cycle e f g (mem_powerset.mp hS) ha]
  calc
    _ = ∑ S∈U.powerset,if P ∧ S=T then val S A B else 0 := sum_congr rfl hterm
    _ = _ := by
      by_cases hp:P
      · rw [sum_eq_single T]
        · simp [P,T,hp,val]
        · intro S _ hne; simp [hne]
        · exact fun hn=>False.elim (hn ht)
      · have hp' : ¬(A∪B=O∪D ∧ D⊆A∩B) := hp
        simp only [hp,false_and,ite_false,sum_const_zero,hp']

#print axioms coeffCyclePair_eq
end Wagner
