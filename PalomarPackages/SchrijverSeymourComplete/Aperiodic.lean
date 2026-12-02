module
public import Core
public import LabelledRank
@[expose] public section
noncomputable section
open Set Submodule BigOperators
namespace DeterminantalKneser
variable {K E G I : Type*} [Field K] [Infinite K] [AddCommGroup G]
variable [Fintype G] [DecidableEq G] [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I] [Nonempty I]
set_option linter.unusedSectionVars false

/-- Aperiodic Schrijver–Seymour inequality for any represented matroid
    over a field with the required finite Fourier basis. -/
theorem labelled_aperiodic_bound (n : ℕ) (b : Module.Basis G K (I→K))
    (hb : FourierBasis b) (v : E→Fin (n+1)→K) (w : E→G)
    (hV : span K (range v) = ⊤)
    (hS : Aperiodic (matrixBaseSums v w)) :
    (∑ g, Module.finrank K (classSpan v w g)) ≤ (matrixBaseSums v w).card + n := by
  let F := labelledMap b v w
  have hD : NoClip (detSpan F) := by
    rw [show detSpan F = baseSpace b (matrixBaseSums v w) from detSpan_labelled b hb v w]
    exact fourier_noClip b hb _ hS
  have H := determinantal_kneser n F (labelledMap_surj b hb v w hV) hD
  rw [show Module.finrank K (LinearMap.range (LinearMap.pi F)) = _ from labelled_rank b v w,
      show detSpan F = _ from detSpan_labelled b hb v w,
      baseSpace_dim] at H
  exact H

#print axioms labelled_aperiodic_bound
end DeterminantalKneser
