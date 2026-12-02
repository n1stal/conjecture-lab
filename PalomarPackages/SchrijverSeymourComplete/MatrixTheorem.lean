module
public import Stabilizer
public import FourierDual
@[expose] public section
noncomputable section
open Set Submodule BigOperators Module
namespace DeterminantalKneser
variable {K E G : Type*} [Field K] [IsAlgClosed K] [Infinite K] [AddCommGroup G]
variable [Fintype G] [DecidableEq G] [Fintype E] [DecidableEq E]
set_option linter.unusedSectionVars false

/-- Schrijver–Seymour's exact stabilizer bound for any matrix-represented matroid
    over an algebraically closed field of characteristic coprime to the group order. -/
theorem schrijver_seymour_matrix (r : ℕ) (v : E→Fin r→K) (w:E→G)
    (hV : span K (range v)=⊤) (hcard : (Fintype.card G:K) ≠ 0) :
    let S := matrixBaseSums v w
    let H := weightStab S
    Fintype.card H * (1 + (∑ q : G ⧸ H,
      finrank K (classSpan v ((QuotientAddGroup.mk' H) ∘ w) q)) - r) ≤ S.card := by
  classical
  dsimp only
  let S := matrixBaseSums v w
  let H := weightStab S
  let wq : E→G ⧸ H := (QuotientAddGroup.mk' H) ∘ w
  have hcardQ : (Fintype.card (G ⧸ H):K) ≠ 0 := by
    intro h
    apply hcard
    have hc := H.card_eq_card_quotient_mul_card_addSubgroup
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at hc
    rw [hc,Nat.cast_mul,h,zero_mul]
  have hS : matrixBaseSums v wq = S.image (QuotientAddGroup.mk' H) :=
    matrixBaseSums_quotient v w H
  have hA : Aperiodic (matrixBaseSums v wq) := by
    rw [hS]
    exact quotient_aperiodic S
  have hbound : 1 + (∑ q:G⧸H,finrank K (classSpan v wq q)) - r ≤
      (matrixBaseSums v wq).card := by
    cases r with
    | zero =>
      have hzero : ∀ q:G⧸H,finrank K (classSpan v wq q)=0 := by
        intro q
        have Hle := (classSpan v wq q).finrank_le
        have H0 : finrank K (Fin 0→K)=0 := by simp
        rw [H0] at Hle
        omega
      simp only [hzero,Finset.sum_const_zero,Nat.add_zero,Nat.sub_zero]
      apply Finset.one_le_card.mpr
      refine ⟨0,(mem_matrixBaseSums v wq 0).mpr ?_⟩
      refine ⟨(fun j => Fin.elim0 j),?_,?_⟩ <;> simp
    | succ n =>
      have Hbound := labelled_aperiodic_bound n (actualFourierBasis hcardQ)
        (actualFourierBasis_isFourier hcardQ) v wq hV hA
      omega
  change Fintype.card H * (1 + (∑ q : G⧸H,finrank K (classSpan v wq q)) - r) ≤ S.card
  rw [quotient_card S,←hS]
  exact Nat.mul_le_mul_left _ hbound

#print axioms schrijver_seymour_matrix
end DeterminantalKneser
