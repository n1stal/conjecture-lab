module
public import RealNSUniversal
@[expose] public section
noncomputable section

open scoped BigOperators
open FiniteQuantumNoUnit
namespace ExpectedPR
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false

section Literal
variable {X Y U V:Type} [Fintype X] [Fintype Y] [Fintype U] [Fintype V]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq U] [DecidableEq V]
variable [Nonempty X] [Nonempty Y]

/-- Combined literal all-real endpoint: exact final probabilities,
synchronized flags on every consistent full transcript, probability-one
termination, and finite explicit mean resource bound in every component.
Each local branch chooses the same ordinary-randomness component. -/
theorem exact_finite_expected_universality (P:NSBehavior X Y U V) :
    ∃ N:ℕ,∃ w:Fin N→ℝ,∃ C:Fin N→Counts X Y U V,
      ∃ k:Fin N→ℕ,∃ Q:(j:Fin N)→Data X Y (Fin (C j).d) (k j),
        (∀ j,0≤w j) ∧ (∑ j,w j=1) ∧
        (∀ j,(Q j).perm=liftPerm (C j) ∧
          (C j).d≤2^(k j) ∧ 2^(k j)<2*(C j).d) ∧
        (∀ j x y α,aliceSuccess (Q j) α ↔
          bobSuccess (Q j) (forward (Q j) x y α)) ∧
        (∀ j,(∑' r:ℕ,(1-pSuccess (A:=Fin (C j).d) (k:=k j))^r*
          pSuccess (A:=Fin (C j).d) (k:=k j))=1) ∧
        (∀ j,meanCalls X Y (Fin (C j).d) (k j)≤
          4*((C j).d:ℝ)*(Kcost X Y (k j):ℝ)) ∧
        (∑ j,w j*meanCalls X Y (Fin (C j).d) (k j))≤
          ∑ j,w j*(4*((C j).d:ℝ)*(Kcost X Y (k j):ℝ)) ∧
        (∀ x y a b,P.prob x y a b=∑ j,w j*coarseFinal (C j) (Q j) x y a b) := by
  obtain ⟨N,w,C,k,Q,hw,hwn,hQ,hRep⟩:=all_real_finite_NS_expected P
  have hcost (j:Fin N) : meanCalls X Y (Fin (C j).d) (k j)≤
      4*((C j).d:ℝ)*(Kcost X Y (k j):ℝ) := by
    letI : Nonempty (Fin (C j).d) := ⟨⟨0,(C j).positive⟩⟩
    have he : 2^(k j)<2*Fintype.card (Fin (C j).d) := by
      simpa using (hQ j).2.2
    simpa using meanCalls_poly (Q j) he
  refine ⟨N,w,C,k,Q,hw,hwn,hQ,?_,?_,hcost,?_,hRep⟩
  · intro j x y α
    exact success_agreement (Q j) x y α
  · intro j
    letI : Nonempty (Fin (C j).d) := ⟨⟨0,(C j).positive⟩⟩
    exact terminates_almost_surely (Q j)
  · apply Finset.sum_le_sum
    intro j hj
    exact mul_le_mul_of_nonneg_left (hcost j) (hw j)

/-- The given-denominator version relevant to the quantitative question:
the finite rational lift uses the specified common denominator, not a
larger denominator picked in advance by the proof. -/
theorem protocol_at_denominator (P:NSBehavior X Y U V)
    (d:ℕ)(hd:0<d)(c:X→Y→U→V→ℕ)
    (hc:∀ x y a b,P.prob x y a b=(c x y a b:ℝ)/(d:ℝ)) :
    ∃ C:Counts X Y U V, C.d=d ∧
      ∃ k:ℕ,∃ Q:Data X Y (Fin C.d) k,
        Q.perm=liftPerm C ∧ d≤2^k ∧ 2^k<2*d ∧
        meanCalls X Y (Fin C.d) k≤4*(d:ℝ)*(Kcost X Y k:ℝ) ∧
        ∀ x y a b,coarseFinal C Q x y a b=P.prob x y a b := by
  let C := countsOfDenominator P d hd c hc
  letI : Nonempty (Fin C.d) := ⟨⟨0,C.positive⟩⟩
  obtain ⟨k,Q,hQ,h1,h2⟩:=data_of_perms (liftPerm C)
  have hCd : C.d=d := rfl
  have hcost := meanCalls_poly Q h2
  refine ⟨C,hCd,k,Q,hQ,?_,?_,?_,?_⟩
  · simpa only [Fintype.card_fin,hCd] using h1
  · simpa only [Fintype.card_fin,hCd] using h2
  · simpa only [Fintype.card_fin,hCd] using hcost
  · intro x y a b
    rw [coarseFinal_exact C Q hQ]
    exact (hc x y a b).symm

end Literal
#print axioms exact_finite_expected_universality
#print axioms protocol_at_denominator
end ExpectedPR
