module

public import CausalProof.BoxCrossedTree
public import CausalProof.BoxLaw

@[expose] public section

/-! Actual counted total variation for arbitrary finite adaptive labelled
orders. This is a separate source-only companion to the sealed common-order
proof; it imports the exact finite tree and exact probability/counting APIs. -/
namespace SameOrderBox.Crossed
open scoped BigOperators
open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

variable {L : Type} [DecidableEq L] [Fintype L]
variable {d : L→ℕ} [∀ i,NeZero (d i)] {e : ℕ} [NeZero e]

def outputPair (P : Protocol d e) (x y : Bool) (a : Digits d) : ZMod e×ZMod e :=
  (outputVec d (P.alice x) a,outputVec d (P.bob y) (forward P x y a))

/-- Actual finite law: the complete labeled outcomes on Alice's side are
uniform, and the unique compatible Bob-side outcomes come from the
proved adaptive labelled tree reconstruction. -/
noncomputable def outputLaw (P : Protocol d e) (x y : Bool) :
    ZMod e×ZMod e→ℚ :=
  SameOrderBox.uniformPush (outputPair P x y)

theorem outside_mass (P : Protocol d e) (x y : Bool) :
    (∑ z ∈ Finset.univ\SameOrderBox.legalSet e x y,outputLaw P x y z)=
      ((FiniteBoxPermutation.bad (abstractWiring P) x y).card:ℚ)/
        ((∏ i,d i : ℕ):ℚ) := by
  classical
  unfold outputLaw
  rw [SameOrderBox.uniformPush_event,digit_card]
  have hs : ((Finset.univ : Finset (Digits d)).filter
      (fun a=>outputPair P x y a∈Finset.univ\SameOrderBox.legalSet e x y)) =
      FiniteBoxPermutation.bad (abstractWiring P) x y := by
    ext a
    simp [SameOrderBox.legalSet,FiniteBoxPermutation.bad,outputPair,
      abstractWiring,paired,FiniteBoxPermutation.shift,SameOrderBox.bitProduct]
  rw [hs]

theorem outputLaw_TV_lower (P : Protocol d e) (x y : Bool) :
    ((FiniteBoxPermutation.bad (abstractWiring P) x y).card:ℚ)/
       ((∏ i,d i : ℕ):ℚ) ≤ TV (outputLaw P x y) (targetLaw e x y) := by
  classical
  letI : Nonempty (Digits d) := ⟨fun _ => 0⟩
  rw [←outside_mass]
  apply SameOrderBox.TV_ge_outside _ _ (legalSet e x y)
  · exact SameOrderBox.uniformPush_nonnegative _
  · intro z hz
    have h : z.2≠z.1+bitProduct x y e := by simpa [legalSet] using hz
    rw [targetLaw_formula,ite_eq_right h]
  · exact SameOrderBox.uniformPush_normalized _
  · exact SameOrderBox.uniformPush_normalized _

theorem average_error_le_mean_TV (P : Protocol d e) :
    averageSupportError P ≤
      meanFour (fun x y => TV (outputLaw P x y) (targetLaw e x y)) := by
  classical
  have h00:=outputLaw_TV_lower P false false
  have h01:=outputLaw_TV_lower P false true
  have h10:=outputLaw_TV_lower P true false
  have h11:=outputLaw_TV_lower P true true
  unfold averageSupportError FiniteBoxPermutation.averageSupportError
  rw [digit_card]
  unfold FiniteBoxPermutation.badCount meanFour
  simp only [Nat.cast_add]
  rw [mul_comm (4:ℚ) ((∏ i,d i : ℕ):ℚ),←div_div]
  simp only [add_div]
  linarith only [h00,h01,h10,h11]

/-- Exact finite denominator error lower, even under arbitrary finite
outcome-dependent local orders of the available distinct resource labels. -/
theorem finite_crossed_mean_TV_lower (P : Protocol d e) (h : ¬e∣∏ i,d i) :
    1/(4*((∏ i,d i : ℕ):ℚ)) ≤
      meanFour (fun x y=>TV (outputLaw P x y) (targetLaw e x y)) :=
  (finite_crossed_error_lower P h).trans (average_error_le_mean_TV P)

#print axioms finite_crossed_mean_TV_lower
end SameOrderBox.Crossed

