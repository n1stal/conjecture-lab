module

public import CausalProof
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.RingTheory.FiniteType
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Data.Finset.Image
public import Mathlib.Tactic.NormNum
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.MeasureTheory.OuterMeasure.AE
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Basic.ENNReal.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Erase
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Group.Pi.Hom
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Algebra.Group.IsCommutative
public import Mathlib.Tactic.Group
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.MeasureTheory.OuterMeasure.Operations

@[expose] public section
namespace CausalBoxRegistry
noncomputable section
open MeasureTheory
open scoped BigOperators ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

/-- The common fixed definite order obstruction, including arbitrary
ordinary probability tapes, adaptive local inputs and a.s. finite
without a uniformly bounded stopping time. -/
theorem common_fixed_order_modular (d : ℕ→ℕ) [∀ j, NeZero (d j)]
    (e : ℕ) [NeZero e] {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (hμ : μ Set.univ=1) (hd : ∀ j,2≤d j) :
    (∃ P : Ω→SameOrderBox.Protocol d e, SameOrderBox.TapeExact μ P) ↔
      ∃ n,e∣SameOrderBox.capacity d n := by
  exact SameOrderBox.probability_tapes_same_order_exact_iff μ hμ hd

/-- Full finite uniform permutation-box classification in one common
fixed resource order. The group is the actual group of normalized
target permutations, rather than just the group of one distinguished
orbit or of possible abstract history pairings. -/
theorem common_fixed_order_monodromy {q : ℕ} [NeZero q] (hq : 2≤q)
    {X Y A : Type} [Fintype X] [Fintype Y] [Fintype A] [Nonempty A]
    (π : X→Y→Equiv.Perm A) (x0 : X) (y0 : Y) :
    (∃ (Ω : Type) (μ : OuterMeasure Ω)
      (P : Ω→CommonMonodromy.GProtocol (CommonMonodromy.constantSizes q) X Y A),
        μ Set.univ=1 ∧ CommonMonodromy.gTapeExact μ P π) ↔
      CommonMonodromy.Admissible q
        (CommonMonodromy.monodromy (CommonMonodromy.normalize π x0 y0)) := by
  exact CommonMonodromy.raw_common_order_exact_iff hq π x0 y0

/-- The group condition is already sufficient using a truly finite
deterministic common budget, with only a uniform base-label seed. -/
theorem common_fixed_order_finite_suffices {q : ℕ} [NeZero q] (hq : 2≤q)
    {X Y A : Type} [Fintype X] [Fintype Y] [Fintype A] [Nonempty A]
    (π : X→Y→Equiv.Perm A) (x0 : X) (y0 : Y) :
    (∃ (n : ℕ) (P : A→CommonMonodromy.GProtocol (CommonMonodromy.constantSizes q) X Y A),
      CommonMonodromy.StopsBy P n ∧
        CommonMonodromy.gTapeExact (CommonMonodromy.uniformOuter A) P π) ↔
    (∃ (Ω : Type) (μ : OuterMeasure Ω)
      (P : Ω→CommonMonodromy.GProtocol (CommonMonodromy.constantSizes q) X Y A),
      μ Set.univ=1 ∧ CommonMonodromy.gTapeExact μ P π) := by
  exact CommonMonodromy.raw_common_order_bounded_iff hq π x0 y0

/-- Finite distinct labeled boxes with arbitrary local crossed and
outcome-adaptive orders. The obstruction and the error lower bound
refer to actual labelled causal trees and counted physical laws. -/
theorem finite_crossed_denominator {L : Type} [DecidableEq L] [Fintype L]
    (d : L→ℕ) [∀ i,NeZero (d i)] (e : ℕ) [NeZero e]
    (P : SameOrderBox.Crossed.Protocol d e) :
    (SameOrderBox.Crossed.Perfect P → e∣∏ i,d i) ∧
    (¬e∣∏ i,d i →
      1/(4*((∏ i,d i : ℕ):ℚ)) ≤
        SameOrderBox.meanFour (fun x y=>
          SameOrderBox.TV (SameOrderBox.Crossed.outputLaw P x y)
            (SameOrderBox.targetLaw e x y))) := by
  exact ⟨SameOrderBox.Crossed.perfect_dvd_product P,
    SameOrderBox.Crossed.finite_crossed_mean_TV_lower P⟩

/-- There is a genuine three-PR trial whose second Alice query label
depends on the first outcome. The exact actual trial distribution
makes failure flags coincide and gives a mod-3 box after independent
fresh trials, with almost-sure success and expected four boxes.
This says nothing about a quantum-superposition of query orders. -/
theorem adaptive_three_PR :
    let d := SameOrderBox.BodorThreePR.dim
    ∃ P : SameOrderBox.Crossed.Protocol d 4,
      (∃ C : SameOrderBox.Crossed.Tagged d→SameOrderBox.Crossed.Tree d 4,
        P.alice true = .query 0 true C ∧
        (∃ C0, C ⟨0,0⟩=.query 1 false C0) ∧
        (∃ C1, C ⟨0,1⟩=.query 2 false C1)) ∧
      (∀ x y (a b : ZMod 4),
        SameOrderBox.Crossed.outputLaw P x y (a,b)=
          if a=3 ∧ b=3 then (1:ℚ)/4
          else if a.val<3 ∧ b.val<3 ∧
            b.val=(a.val+(if x && y then 1 else 0))%3
          then 1/4 else 0) ∧
      (∀ x y (a b : Fin 3),
        (∑' j : ℕ,(1/4:ℝ)^j*
          (SameOrderBox.Crossed.outputLaw P x y
            ((a.val:ZMod 4),(b.val:ZMod 4)):ℝ))=
          if b.val=(a.val+(if x && y then 1 else 0))%3 then 1/3 else 0) ∧
      ((∑' j : ℕ,(1/4:ℝ)^j*(3/4:ℝ))=1) ∧
      (3*(∑' j : ℕ,(1/4:ℝ)^j)=4) := by
  classical
  let P := SameOrderBox.BodorThreePR.trial
  have hstep : ∀ x y (a b : Fin 3),
      (SameOrderBox.Crossed.outputLaw P x y ((a.val:ZMod 4),(b.val:ZMod 4)):ℝ)=
        SameOrderBox.BodorThreePR.successMass x y a b := by
    intro x y a b
    change (((SameOrderBox.BodorThreePR.trialCount x y
      (a.val:ZMod 4) (b.val:ZMod 4):ℚ)/
      (Fintype.card SameOrderBox.BodorThreePR.D:ℚ):ℚ):ℝ)=
      (SameOrderBox.BodorThreePR.trialCount x y
        (a.val:ZMod 4) (b.val:ZMod 4):ℝ)/8
    rw [show Fintype.card SameOrderBox.BodorThreePR.D=8 by decide +kernel]
    norm_num [Rat.cast_div,Rat.cast_natCast]
  refine ⟨P,?_,?_,?_,SameOrderBox.BodorThreePR.almostSure_repeat,
    SameOrderBox.BodorThreePR.expected_distinct_PR⟩
  · change ∃ C : SameOrderBox.Crossed.Tagged SameOrderBox.BodorThreePR.dim→
      SameOrderBox.Crossed.Tree SameOrderBox.BodorThreePR.dim 4,
      SameOrderBox.BodorThreePR.aliceTree true = .query 0 true C ∧
        (∃ C0, C ⟨0,0⟩=.query 1 false C0) ∧
        (∃ C1, C ⟨0,1⟩=.query 2 false C1)
    unfold SameOrderBox.BodorThreePR.aliceTree
    refine ⟨_,rfl,?_,?_⟩
    · refine ⟨(fun ss => .query 2 (true && decide ((ss.2:ZMod 2)=0))
          fun tt => .leaf (SameOrderBox.BodorThreePR.cycleLabel 0 ss.2 tt.2)),?_⟩
      rfl
    · refine ⟨(fun tt => .query 1 (true && decide ((tt.2:ZMod 2)=1))
          fun ss => .leaf (SameOrderBox.BodorThreePR.cycleLabel 1 ss.2 tt.2)),?_⟩
      simp [SameOrderBox.BodorThreePR.dim,
        show (1:ZMod 2) ≠ 0 by decide]
      split_ifs with h
      · change (1:ZMod 2)=0 at h
        exact False.elim ((by decide : (1:ZMod 2)≠0) h)
      · rfl
  · intro x y a b
    simpa [P,SameOrderBox.BodorThreePR.good] using
      SameOrderBox.BodorThreePR.actual_trial_mass x y a b
  · intro x y a b
    rw [hstep x y a b]
    exact SameOrderBox.BodorThreePR.exact_after_repeat x y a b

#print axioms common_fixed_order_modular
#print axioms common_fixed_order_monodromy
#print axioms common_fixed_order_finite_suffices
#print axioms finite_crossed_denominator
#print axioms adaptive_three_PR

end
end CausalBoxRegistry
