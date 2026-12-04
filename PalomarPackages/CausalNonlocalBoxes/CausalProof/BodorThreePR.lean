module

public import CausalProof.BoxCrossedLaw
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

/-! Bodor--Kálmán--Koniorczyk (PRA 106, 012223 (2022), §IV)
ask for a useful three-box protocol whose actual query order depends on
a previous box output. This source-only bridge gives the three-PR trial
with synchronized rejection and exact geometric repeat. Its local trees
are genuine labeled queries, not an assumed arbitrary permutation. -/
namespace SameOrderBox.BodorThreePR
open scoped BigOperators
open FiniteQuantumNoUnit
open Crossed
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000

abbrev Label := Fin 3
def dim (_ : Label) : ℕ := 2
instance (i : Label) : NeZero (dim i) := ⟨by change (2:ℕ)≠0; decide⟩
abbrev D := Digits dim
abbrev Tr := Tree dim 4

/-- Values 0,1,2 are the successful cyclic labels. Value 3 is a local
failure flag. Precisely the two vertices with tail 10 are rejected. -/
def cycleLabel (r s t : ZMod 2) : ZMod 4 :=
  if s=1 ∧ t=0 then 3 else
  if r=0 then
    if s=0 then (if t=0 then 0 else 1) else 2
  else
    if s=0 then (if t=0 then 2 else 1) else 0

def aliceTree (x : Bool) : Tr :=
  .query 0 x fun rr =>
    let r : ZMod 2 := rr.2
    if r=0 then
      .query 1 false fun ss =>
        let s : ZMod 2 := ss.2
        .query 2 (x && decide (s=0)) fun tt =>
          .leaf (cycleLabel r s tt.2)
    else
      .query 2 false fun tt =>
        let t : ZMod 2 := tt.2
        .query 1 (x && decide (t=1)) fun ss =>
          .leaf (cycleLabel r ss.2 t)

def bobTree (y : Bool) : Tr :=
  .query 0 y fun rr =>
    .query 1 y fun ss =>
      .query 2 y fun tt =>
        .leaf (cycleLabel rr.2 ss.2 tt.2)

theorem alice_wf (x : Bool) : WellFormed dim Finset.univ (aliceTree x) := by
  unfold aliceTree WellFormed
  constructor
  · simp
  · intro r
    dsimp
    split <;> simp [WellFormed]

theorem bob_wf (y : Bool) : WellFormed dim Finset.univ (bobTree y) := by
  simp [bobTree,WellFormed]

def trial : Crossed.Protocol dim 4 where
  alice := aliceTree
  bob := bobTree
  alice_wf := alice_wf
  bob_wf := bob_wf

/-- Actual one-trial finite count on all eight independent PR histories. -/
def trialCount (x y : Bool) (a b : ZMod 4) : ℕ :=
  ((Finset.univ : Finset D).filter (fun u => Crossed.outputPair trial x y u=(a,b))).card

def good (x y : Bool) (a b : ZMod 4) : Prop :=
  a.val<3 ∧ b.val<3 ∧ b.val=(a.val+(if x && y then 1 else 0))%3

instance goodDecidable (x y : Bool) (a b : ZMod 4) : Decidable (good x y a b) := by
  unfold good
  infer_instance

/-- The literal eight-history truth table, checked by the kernel.
Each successful legal pair occurs twice and the joint failure pair
occurs twice; no one-sided failure can occur. -/
theorem trialCount_formula : ∀ x y a b,
    trialCount x y a b =
      if a=3 ∧ b=3 then 2 else if good x y a b then 2 else 0 := by
  decide +kernel

/-- All actual resource-digit assignments have probability 1/8. -/
theorem actual_trial_mass (x y : Bool) (a b : ZMod 4) :
    Crossed.outputLaw trial x y (a,b)=
      if a=3 ∧ b=3 then (1:ℚ)/4 else if good x y a b then 1/4 else 0 := by
  classical
  unfold Crossed.outputLaw SameOrderBox.uniformPush
  have hc : Fintype.card D=8 := by decide +kernel
  rw [hc]
  change (trialCount x y a b:ℚ)/8=_
  rw [trialCount_formula]
  split
  · norm_num
  · split <;> norm_num

theorem synchronized_failure (x y : Bool) :
    Crossed.outputLaw trial x y (3,3)=1/4 := by
  rw [actual_trial_mass]
  norm_num

noncomputable def successMass (x y : Bool) (a b : Fin 3) : ℝ :=
  (trialCount x y (a.val:ZMod 4) (b.val:ZMod 4):ℝ)/8

noncomputable def targetMass (x y : Bool) (a b : Fin 3) : ℝ :=
  if b.val=(a.val+(if x && y then 1 else 0))%3 then 1/3 else 0

theorem success_formula (x y : Bool) (a b : Fin 3) :
    successMass x y a b=(3/4:ℝ)*targetMass x y a b := by
  unfold successMass targetMass
  -- This is a tiny literal finite check, using the already proved count
  -- formula and the actual Fin3 residue interpretation.
  have ha : (a.val:ZMod 4).val=a.val := by
    rw [ZMod.val_natCast]
    exact Nat.mod_eq_of_lt (by omega)
  have hb : (b.val:ZMod 4).val=b.val := by
    rw [ZMod.val_natCast]
    exact Nat.mod_eq_of_lt (by omega)
  have ha3 : (a.val:ZMod 4)≠3 := by
    intro h
    have hh:=congrArg ZMod.val h
    have hz : (3:ZMod 4).val=3 := by decide
    rw [ha,hz] at hh
    omega
  rw [trialCount_formula]
  have h0 : ¬((a.val:ZMod 4)=3 ∧ (b.val:ZMod 4)=3) := fun h=>ha3 h.1
  rw [ite_eq_right h0]
  have hg : good x y (a.val:ZMod 4) (b.val:ZMod 4) ↔
      b.val=(a.val+(if x && y then 1 else 0))%3 := by
    unfold good
    rw [ha,hb]
    simp [a.isLt,b.isLt]
  by_cases h : b.val=(a.val+(if x && y then 1 else 0))%3
  · rw [ite_eq_left (hg.mpr h),ite_eq_left h]
    norm_num
  · rw [ite_eq_right (fun hh=>h (hg.mp hh)),ite_eq_right h]
    norm_num

/-- Both local failure flags coincide. On failure the parties discard
only their current trial outcomes and independently use three fresh
labeled boxes, with no communication or external postselection. -/
noncomputable def finalMass (x y : Bool) (a b : Fin 3) : ℝ :=
  ∑' j : ℕ,(1/4:ℝ)^j*successMass x y a b

theorem exact_after_repeat (x y : Bool) (a b : Fin 3) :
    finalMass x y a b=targetMass x y a b := by
  unfold finalMass
  rw [tsum_mul_right,tsum_geometric_of_lt_one (by norm_num : 0≤(1/4:ℝ))
    (by norm_num : (1/4:ℝ)<1),success_formula]
  ring

theorem almostSure_repeat :
    (∑' j : ℕ,(1/4:ℝ)^j*(3/4:ℝ))=1 := by
  rw [tsum_mul_right,tsum_geometric_of_lt_one (by norm_num : 0≤(1/4:ℝ))
    (by norm_num : (1/4:ℝ)<1)]
  norm_num

/-- The actual repeat uses exactly three distinct boxes per trial. -/
theorem expected_distinct_PR :
    3*(∑' j : ℕ,(1/4:ℝ)^j)=4 := by
  rw [tsum_geometric_of_lt_one (by norm_num : 0≤(1/4:ℝ))
    (by norm_num : (1/4:ℝ)<1)]
  norm_num

#print axioms trialCount_formula
#print axioms actual_trial_mass
#print axioms exact_after_repeat
#print axioms expected_distinct_PR
end SameOrderBox.BodorThreePR

