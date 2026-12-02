module
public import GeneralWeighted

@[expose] public section
namespace BinaryTwoClub
open Matrix Finset
open scoped BigOperators
variable {K J R I:Type*} [Field K] [CharP K 2]
  [Fintype J] [DecidableEq J]

omit [CharP K 2] [Fintype J] [DecidableEq J] in
theorem many_product_sum {I R:Type*}[Fintype I][DecidableEq I][Fintype R]
    (M:Matrix I I K) (a:R→I→K)
    (h:∀S:Finset I,principal M S=∑r:R,∏i∈S,a r i) (d:I→K):
    (diagonal d+M).det=∑r:R,∏i:I,(d i+a r i) := by
  rw [diagonal_add_expansion]
  simp_rw [h,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro r _
  rw [show (∏i:I,(d i+a r i))=∏i:I,(a r i+d i) from by
    apply prod_congr rfl;intro i _;exact add_comm _ _]
  rw [Fintype.prod_add]
  apply sum_congr rfl
  intro S _
  exact mul_comm _ _

abbrev GI (J:Type*) := Fin 2⊕(Fin 3⊕J)

def firstFive (J:Type*) : Fin 5→GI J :=
  ![Sum.inl 0,Sum.inl 1,Sum.inr (Sum.inl 0),Sum.inr (Sum.inl 1),Sum.inr (Sum.inl 2)]

theorem many_label_principal_impossible (M:Matrix (GI J) (GI J) K)
    (a:(Fin 3⊕J)→GI J→K)
    (ha:∀i,Function.Injective (fun r=>a r i))
    (h:∀S:Finset (GI J),principal M S=∑r:Fin 3⊕J,∏i∈S,a r i):False := by
  let A : Matrix (Fin 2) (Fin 2) K := M.submatrix Sum.inl Sum.inl
  let B : Matrix (Fin 2) (Fin 3⊕J) K := M.submatrix Sum.inl Sum.inr
  let C : Matrix (Fin 3⊕J) (Fin 2) K := M.submatrix Sum.inr Sum.inl
  let D₀ : Matrix (Fin 3⊕J) (Fin 3⊕J) K := M.submatrix Sum.inr Sum.inr
  let dfix : J→K := fun j=>a (Sum.inr j) (Sum.inr (Sum.inr j))
  let D : Matrix (Fin 3⊕J) (Fin 3⊕J) K := D₀+diagonal (Sum.elim (fun _=>0) dfix)
  let small : Fin 3→Fin 5→K := fun r i=>a (Sum.inl r) (firstFive J i)
  let weights : Fin 3→K := fun r=>∏j:J,(dfix j+a (Sum.inl r) (Sum.inr (Sum.inr j)))
  have hs :∀i,Function.Injective (fun r=>small r i) := by
    intro i r s he
    have eq : (Sum.inl r:Fin 3⊕J)=Sum.inl s := ha _ he
    exact Sum.inl.inj eq
  have hw :∀r,weights r≠0 := by
    intro r
    unfold weights
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    rw [ne_eq,CharTwo.add_eq_zero]
    intro hh
    have he : (Sum.inr j:Fin 3⊕J)=Sum.inl r := ha _ hh
    cases he
  apply weighted_block_impossible A B C D small weights hs hw
  intro x y z u v
  let tail:Fin 3→K := ![z,u,v]
  let d:GI J→K := Sum.elim (![x,y]:Fin 2→K) (Sum.elim tail dfix)
  have hmat : fromBlocks (A+diagonal ![x,y]) B C (addFree D tail)=
      diagonal d+M := by
    ext i j
    rcases i with i|i <;> rcases j with j|j
    · change M (Sum.inl i) (Sum.inl j)+diagonal (![x,y]:Fin 2→K) i j =
        diagonal d (Sum.inl i) (Sum.inl j)+M (Sum.inl i) (Sum.inl j)
      by_cases he:i=j <;> simp [d,he,add_comm]
    · change M (Sum.inl i) (Sum.inr j) = diagonal d (Sum.inl i) (Sum.inr j)+M (Sum.inl i) (Sum.inr j)
      simp
    · change M (Sum.inr i) (Sum.inl j) = diagonal d (Sum.inr i) (Sum.inl j)+M (Sum.inr i) (Sum.inl j)
      simp
    · change M (Sum.inr i) (Sum.inr j)+diagonal (Sum.elim (fun _=>0) dfix) i j+
        diagonal (Sum.elim tail (fun _=>0)) i j = diagonal d (Sum.inr i) (Sum.inr j)+M (Sum.inr i) (Sum.inr j)
      by_cases he:i=j
      · subst j
        rcases i with i|i <;> simp [d,add_comm]
      · have hn : (Sum.inr i:GI J)≠Sum.inr j := fun h=>he (Sum.inr.inj h)
        simp [he,hn]
  change (fromBlocks (A+diagonal ![x,y]) B C (addFree D tail)).det=_
  rw [hmat,many_product_sum M a h,Fintype.sum_sum_type]
  have hz (j:J): (∏ i:GI J,(d i+a (Sum.inr j) i))=0 := by
    apply Finset.prod_eq_zero (i:=Sum.inr (Sum.inr j)) (mem_univ _)
    exact CharTwo.add_self_eq_zero _
  simp_rw [hz]
  simp only [sum_const_zero,add_zero]
  apply sum_congr rfl
  intro r _
  rw [Fintype.prod_sum_type,Fintype.prod_sum_type]
  simp [d,tail,small,weights,firstFive,tailWeight,Fin.prod_univ_succ]
  ring

#print axioms many_label_principal_impossible
end BinaryTwoClub
