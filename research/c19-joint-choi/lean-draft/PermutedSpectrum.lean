module
public import RatioGrouping

@[expose] public section
namespace C19
noncomputable section
open Matrix Finset Complex MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal ComplexOrder ComplexConjugate InnerProductSpace RealInnerProductSpace
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 600000

theorem fullLocals_rowLaw (h c:ℕ) (hc:c≤4) (q:ℝ):
    rowLaw (fun (_:Qubit) (a:Hidden (h+1))=>jointProb (fullLocals h c q) a)=
      gapRowLaw (gapSet (4*4^h) (c*4^h)) q := by
  apply Measure.ext_of_charFun
  funext t
  rw [gapRowLaw,rowLaw_char,rowLaw_char]
  apply Finset.prod_congr rfl
  intro i _
  exact Fintype.prod_equiv (gapEquiv h c hc)
    (fun a:Hidden (h+1)=>(1-((jointProb (fullLocals h c q) a*t i:ℝ):ℂ)*Complex.I)⁻¹)
    (fun e:↥(gapSet (4*4^h) (c*4^h))=>(1-((spectrumWeight _ q e.val*t i:ℝ):ℂ)*Complex.I)⁻¹)
    (by intro a; rw [fullLocals_jointProb h c hc];rfl)

theorem fullLocals_born_diag (h c:ℕ) (hc:c≤4) (q:ℝ) :
    (bornLaw (jointChoi (fullLocals h c q))).map diagonalObs=
      rowBorn (gapRowLaw (gapSet (4*4^h) (c*4^h)) q) := by
  rw [born_joint_diagonal,born_diagonal_row,fullLocals_rowLaw h c hc q]

theorem fullLocals_born_diag_mass (h c:ℕ) (hc:c≤4) (q:ℝ) (hq:0 < q) :
    (bornLaw (jointChoi (fullLocals h c q))).map diagonalObs Set.univ=1 := by
  rw [fullLocals_born_diag h c hc q]
  apply gapBorn_mass _ _ hq
  apply gap_nonempty
  · positivity
  · exact Nat.mul_le_mul_right _ hc

theorem fullLocals_born_diag_eq (h:ℕ) (q:ℝ) (hq:1 < q)
    (hroot:q*(q^(4^h:ℕ))^5=1+q^(4^h:ℕ)+(q^(4^h:ℕ))^2) :
    (bornLaw (jointChoi (fullLocals h 2 q))).map diagonalObs=
      (bornLaw (jointChoi (fullLocals h 3 q))).map diagonalObs := by
  rw [fullLocals_born_diag h 2 (by decide) q,fullLocals_born_diag h 3 (by decide) q]
  exact gapBorn_flip (4^h) (by positivity) q hq hroot

#print axioms fullLocals_born_diag_eq
end
end C19
