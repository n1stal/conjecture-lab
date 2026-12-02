module
public import QHitHistoryCoefficient
@[expose] public section
namespace QHit
open Finset Polynomial Classical
open scoped BigOperators
noncomputable section
universe u v
variable {K:Type u} [hK:Field K] [hF:Fintype K]

/-- The literal normalized polynomial coefficient counts decorated quotient-line
histories, indexed by their exact number of hits. -/
theorem scaledHit_eq_history_card (m:ℕ):
    ∀ {V:Type v} [AddCommGroup V] [Module K V] [Fintype V]
      (U:Fin m→Submodule K V), m≤Module.finrank K V →
      ∀ i:ℕ,(scaledHit U).coeff i=(Nat.card (HitHistory m U i):ℚ) := by
  induction m with
  | zero =>
    intro V _ _ _ U _ i
    rw [hitHistory_card_zero]
    unfold scaledHit commonScale
    rw [rowPoly_empty]
    simp only [range_zero,prod_empty,pow_zero,div_one,map_one,one_mul,coeff_one]
    by_cases hi:i=0 <;> simp [hi]
  | succ m ih =>
    intro V _ _ _ U hm i
    rw [scaledHit_line_history U (by omega),coeff_C_mul,finsetSum_coeff,mul_sum,
      hitHistory_card_step,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro L _
    let := lineQuotFintype L.val
    have hdim:=L.val.finrank_quotient_add_finrank
    rw [L.property] at hdim
    have hp:=ih (lineImageRows (tail U) L.val) (by omega)
    have hz:∀j:ℕ,m < j → (scaledHit (lineImageRows (tail U) L.val)).coeff j=0 := by
      intro j hj
      rw [hp j,hitHistory_card_above m (lineImageRows (tail U) L.val) j hj]
      simp
    rw [lineHistory_coeff U L i hz,hp]
    push_cast
    split_ifs <;> simp

/-- A canonical finite combinatorial set for every q-hit number, answering
the explicit cardinality formulation of Lewis–Morales Question 6.1. -/
theorem lewis_morales_question_6_1 {m n:ℕ}
    (B:Finset (Fin m×Fin n)) (hm:m≤n) (i:ℕ) :
    Finite (HitHistory m (boardSupport (K:=K) B) i) ∧
      (boardHit (K:=K) B).coeff i =
        (Nat.card (HitHistory m (boardSupport (K:=K) B) i):ℚ) := by
  refine ⟨hitHistory_finite m (boardSupport (K:=K) B) i,?_⟩
  rw [boardHit_eq_scaledHit B hm]
  apply scaledHit_eq_history_card
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  exact hm

#print axioms scaledHit_eq_history_card
#print axioms lewis_morales_question_6_1
end
end QHit
