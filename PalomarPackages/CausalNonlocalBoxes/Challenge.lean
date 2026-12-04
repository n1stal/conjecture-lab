module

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
open scoped BigOperators ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
set_option maxRecDepth 4096

/-! Independent physical model. Only Mathlib is imported here.
The names below intentionally agree with the proof project, but they are
defined here directly from finite local histories, independent resource
digits, chronological labelled local trees and actual tape probabilities.
No endpoint, proof assumption or unconstrained permutation stand-in is
imported. The few proof-valued fields enforce ordinary model validity. -/

namespace SameOrderBox

@[reducible] def History (d : ℕ → ℕ) : ℕ → Type
  | 0 => Unit
  | n+1 => History d n × ZMod (d n)

def capacity (d : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => capacity d n * d n

instance historyDecEq (d : ℕ → ℕ) (n : ℕ) : DecidableEq (History d n) := by
  induction n with
  | zero => change DecidableEq Unit; infer_instance
  | succ n ih =>
    letI := ih
    change DecidableEq (History d n × ZMod (d n))
    infer_instance

noncomputable instance historyFintype (d : ℕ → ℕ) [∀ j, NeZero (d j)]
    (n : ℕ) : Fintype (History d n) := by
  induction n with
  | zero => change Fintype Unit; infer_instance
  | succ n ih =>
    letI := ih
    change Fintype (History d n × ZMod (d n))
    infer_instance

inductive Extends (d : ℕ → ℕ) : (n m : ℕ) → History d n → History d m → Prop
  | refl {n} (a : History d n) : Extends d n n a a
  | step {n m} {a : History d n} {b : History d m}
      (h : Extends d n m a b) (z : ZMod (d m)) :
      Extends d n (m+1) a (b,z)

@[reducible] def Shift (d : ℕ → ℕ) : ℕ → Type
  | 0 => Unit
  | n+1 => Shift d n × (History d n → ZMod (d n))

def run (d : ℕ → ℕ) : {n : ℕ} → Shift d n → History d n → History d n
  | 0, _, a => a
  | n+1, T, a => (run d T.1 a.1, a.2 + T.2 a.1)

structure PrefixShift (d : ℕ → ℕ) where
  map : (n : ℕ) → Shift d n
  compatible : ∀ n (a : History d n) (z : ZMod (d n)),
    (run d (map (n+1)) (a,z)).1 = run d (map n) a

namespace PrefixShift
variable {d : ℕ → ℕ}

def apply (T : PrefixShift d) (n : ℕ) : History d n → History d n := run d (T.map n)

end PrefixShift

abbrev Inputs (d : ℕ → ℕ) := Bool → (n : ℕ) → History d n → Bool

def bitProduct (x y : Bool) (e : ℕ) : ZMod e := if x && y then 1 else 0

structure LocalStrategy (d : ℕ → ℕ) (e : ℕ) where
  input : Inputs d
  output : Bool → (n : ℕ) → History d n → Option (ZMod e)
  stable : ∀ (x : Bool) {n m} {a : History d n} {b : History d m} {v : ZMod e},
    Extends d n m a b → output x n a = some v → output x m b = some v

structure Protocol (d : ℕ → ℕ) (e : ℕ) where
  alice : LocalStrategy d e
  bob : LocalStrategy d e

/-- Recursive physical wiring: on the next genuine d_n-box, Alice supplies
her input based on Alice's previous outcomes and Bob supplies his based
on Bob's previous outcomes. Alice's new digit is uniform and Bob's is
its translation by the product of the chosen binary inputs. -/
def wire (d : ℕ → ℕ) (f g : Inputs d) (x y : Bool) :
    (n : ℕ) → Shift d n
  | 0 => ()
  | n+1 => let T := wire d f g x y n
    (T, fun a => bitProduct (f x n a) (g y n (run d T a)) (d n))

def wiring (d : ℕ → ℕ) (f g : Inputs d) (x y : Bool) : PrefixShift d where
  map := wire d f g x y
  compatible := by intro n a z; rfl

def protocolMap {d : ℕ → ℕ} {e : ℕ} (P : Protocol d e) (x y : Bool) :
    PrefixShift d := wiring d P.alice.input P.bob.input x y

variable {d : ℕ → ℕ} {e : ℕ}

def Halt (S : LocalStrategy d e) (x : Bool) (n : ℕ) (a : History d n) : Prop :=
  ∃ v, S.output x n a = some v

end SameOrderBox

namespace SameOrderBox
open MeasureTheory
open Finset
open scoped BigOperators ENNReal

variable {Ω : Type*} {M : Type*} [FunLike M (Set Ω) ℝ≥0∞]
  [OuterMeasureClass M Ω]
variable {d : ℕ → ℕ} [∀ j, NeZero (d j)] {e : ℕ}

/-- Independent uniform resource cylinder and arbitrary external tape law. -/
noncomputable def tapeEventMass (μ : M) {n : ℕ}
    (p : Ω → History d n → Prop) : ℝ≥0∞ :=
  (∑ a : History d n, μ {ω | p ω a}) / (capacity d n : ℝ≥0∞)

/-- The mass of all as-yet-unhalted histories on one side at level n. -/
noncomputable def tapeHaltDeficit (μ : M) (S : Ω → LocalStrategy d e)
    (x : Bool) (n : ℕ) : ℝ≥0∞ :=
  tapeEventMass μ (fun ω a => ¬Halt (S ω) x n a)

def TapeAS (μ : M) (S : Ω → LocalStrategy d e) : Prop :=
  ∀ x n (ε : ℝ≥0∞), 0 < ε →
    ∃ m, n ≤ m ∧ tapeHaltDeficit μ S x m < ε

/-- Each joint finite output event uses the true paired local histories of
the recursive common-order wiring (at a fixed joint tape). -/
noncomputable def tapePairMass (μ : M) (P : Ω → Protocol d e)
    (x y : Bool) (n : ℕ) (v w : ZMod e) : ℝ≥0∞ :=
  tapeEventMass μ (fun ω a =>
    (P ω).alice.output x n a = some v ∧
    (P ω).bob.output y n ((protocolMap (P ω) x y).apply n a) = some w)

noncomputable def tapeTarget (e : ℕ) (x y : Bool) (v w : ZMod e) : ℝ≥0∞ :=
  if w = v + bitProduct x y e then 1/(e:ℝ≥0∞) else 0

/-- Cumulative cylinder law. Since local output determinations are stable,
the supremum in n is exactly the probability of the eventual output event. -/
def TapeExact (μ : M) (P : Ω → Protocol d e) : Prop :=
  TapeAS μ (fun ω => (P ω).alice) ∧
  TapeAS μ (fun ω => (P ω).bob) ∧
  ∀ x y v w, (⨆ n, tapePairMass μ P x y n v w) = tapeTarget e x y v w

end SameOrderBox

namespace SameOrderBox
open scoped BigOperators
open Finset

section Generic
variable {Ω β : Type*} [Fintype Ω] [DecidableEq Ω]
  [Fintype β] [DecidableEq β]

noncomputable def uniformPush (f : Ω → β) (z : β) : ℚ :=
  (((Finset.univ : Finset Ω).filter (fun a => f a=z)).card : ℚ) /
    (Fintype.card Ω : ℚ)

def TV (p q : β→ℚ) : ℚ := (∑ z,|p z-q z|)/2

end Generic

variable {d : ℕ→ℕ} [∀ j,NeZero (d j)]
  {e n : ℕ} [NeZero e]

def targetPair (e : ℕ) (x y : Bool) (z : ZMod e) : ZMod e × ZMod e :=
  (z,z+bitProduct x y e)

noncomputable def targetLaw (e : ℕ) [NeZero e] (x y : Bool) :
    ZMod e × ZMod e → ℚ := uniformPush (targetPair e x y)

def meanFour (f : Bool→Bool→ℚ) : ℚ :=
  (f false false+f false true+f true false+f true true)/4

end SameOrderBox

namespace FiniteQuantumNoUnit
inductive LocalTree (L X U O : Type) where
  | leaf (o : O)
  | query (resource : L) (input : X) (children : U → LocalTree L X U O)

end FiniteQuantumNoUnit

namespace FiniteBoxPermutation
def shift (x y : Bool) (e : ℕ) : ZMod e := if x && y then 1 else 0

end FiniteBoxPermutation

namespace SameOrderBox.Crossed
open scoped BigOperators
open FiniteQuantumNoUnit

variable {L : Type} [DecidableEq L] (d : L → ℕ)

abbrev Digits := (i : L) → ZMod (d i)
abbrev Tagged := Σ i : L, ZMod (d i)
abbrev Tree (e : ℕ) := LocalTree L Bool (Tagged d) (ZMod e)

/-- Every visited query label is unused, on every physically allowed branch. -/
def WellFormed {e : ℕ} (R : Finset L) : Tree d e → Prop
  | .leaf _ => True
  | .query r _ children =>
      r ∈ R ∧ ∀ z : ZMod (d r), WellFormed (R.erase r) (children ⟨r,z⟩)

/-- Complete labelled inputs, determined by the chronological local queries.
Every unused label is padded by input zero after the local output is fixed. -/
def inputVec {e : ℕ} (t : Tree d e) (a : Digits d) : L → Bool :=
  match t with
  | .leaf _ => fun _ => false
  | .query r x children =>
    Function.update (inputVec (children ⟨r,a r⟩) a) r x

def outputVec {e : ℕ} (t : Tree d e) (a : Digits d) : ZMod e :=
  match t with
  | .leaf o => o
  | .query r _ children => outputVec (children ⟨r,a r⟩) a

def signedValue (plus : Bool) (i : L) (base : ZMod (d i))
    (remote own : Bool) : ZMod (d i) :=
  if plus then base + FiniteBoxPermutation.shift remote own (d i)
  else base - FiniteBoxPermutation.shift remote own (d i)

/-- Follow the actual local adaptive labelled decision tree. The next
query label may depend arbitrarily on previously read outcomes.
Unused coordinates retain the base digit because their padded input is 0. -/
def translated {e : ℕ} (plus : Bool) (t : Tree d e)
    (base : Digits d) (remote : L → Bool) : Digits d :=
  match t with
  | .leaf _ => base
  | .query r x children =>
    let z := signedValue d plus r (base r) (remote r) x
    Function.update (translated plus (children ⟨r,z⟩) base remote) r z

variable [Fintype L]

/-- Finite actual local labelled trees; neither common order nor a shared
query schedule is required. Every physical branch queries each label at
most once. A party can stop early and ignore padded suffix labels. -/
structure Protocol (e : ℕ) where
  alice : Bool → Tree d e
  bob : Bool → Tree d e
  alice_wf : ∀ x, WellFormed d Finset.univ (alice x)
  bob_wf : ∀ y, WellFormed d Finset.univ (bob y)

variable {d} {e : ℕ}

def forward (P : Protocol d e) (x y : Bool) (a : Digits d) : Digits d :=
  translated d true (P.bob y) a (inputVec d (P.alice x) a)

def Perfect (P : Protocol d e) : Prop :=
  ∀ x y a, outputVec d (P.bob y) (forward P x y a) =
    outputVec d (P.alice x) a + FiniteBoxPermutation.shift x y e

end SameOrderBox.Crossed

namespace SameOrderBox.Crossed
open scoped BigOperators
open Finset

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

end SameOrderBox.Crossed

namespace SameOrderBox.BodorThreePR
open FiniteQuantumNoUnit
open Crossed

abbrev Label := Fin 3
def dim (_ : Label) : ℕ := 2
instance (i : Label) : NeZero (dim i) := ⟨by change (2:ℕ)≠0; decide⟩

end SameOrderBox.BodorThreePR

namespace CommonMonodromy
open SameOrderBox
noncomputable section

def constantSizes (q:ℕ):ℕ→ℕ := fun _=>q

instance (q:ℕ)[NeZero q](j:ℕ):NeZero (constantSizes q j):=‹NeZero q›

abbrev GInputs (d:ℕ → ℕ)(X:Type*) := X → (n:ℕ) → History d n → Bool

/-- Arbitrary finite external input alphabet and common fixed resource
order, with stable local stopping and arbitrary adaptive local inputs. -/
structure GLocal (d:ℕ → ℕ)(X A:Type*) where
  input:GInputs d X
  output:X → (n:ℕ) → History d n → Option A
  stable:∀ x {n m:ℕ}{u:History d n}{v:History d m}{a:A},
    Extends d n m u v → output x n u=some a → output x m v=some a

structure GProtocol (d:ℕ → ℕ)(X Y A:Type*) where
  alice:GLocal d X A
  bob:GLocal d Y A

/-- Literal recursive same-order modular coupling of local histories. -/
def gWire (d:ℕ → ℕ){X Y:Type*}(f:GInputs d X)(g:GInputs d Y)(x:X)(y:Y):
    (n:ℕ) → Shift d n
  | 0 => ()
  | n+1 => let T:=gWire d f g x y n
    (T,fun a => bitProduct (f x n a) (g y n (run d T a)) (d n))

def gMap {d:ℕ → ℕ}{X Y A:Type*}(P:GProtocol d X Y A)(x:X)(y:Y):PrefixShift d where
  map:=gWire d P.alice.input P.bob.input x y
  compatible:=by intro n a b;rfl

def gHalt {d:ℕ → ℕ}{X A:Type*}(S:GLocal d X A)(x:X)(n:ℕ)(a:History d n):Prop :=
  ∃ v,S.output x n a=some v

variable {d:ℕ → ℕ}{X Y A:Type*}

def normalize (π:X → Y → Equiv.Perm A)(x0:X)(y0:Y)(x:X)(y:Y):Equiv.Perm A :=
  (π x0 y)⁻¹ * π x y * (π x y0)⁻¹ * π x0 y0

def monodromy (π:X → Y → Equiv.Perm A):Subgroup (Equiv.Perm A) :=
  Subgroup.closure (Set.range (fun p:X×Y => π p.1 p.2))

def Admissible (q:ℕ)(G:Type*)[Group G]:Prop :=
  Group.IsSolvable G ∧ ∃ k:ℕ,Nat.card G∣q^k

end
end CommonMonodromy

namespace CommonMonodromy
open SameOrderBox MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

local instance (p:Prop):Decidable p:=Classical.propDecidable p

variable {Ω M:Type*}[FunLike M (Set Ω) ℝ≥0∞][OuterMeasureClass M Ω]
variable {d:ℕ → ℕ}[∀j,NeZero (d j)]{X Y A:Type*}

/-- Cumulative local nonhalting mass for arbitrary ordinary tape
distribution, independent of the uniform resource prefix. -/
def gDeficit {I:Type*}(μ:M)(S:Ω → GLocal d I A)(x:I)(n:ℕ):ℝ≥0∞ :=
  tapeEventMass μ (fun ω w => ¬gHalt (S ω) x n w)

def gTapeAS {I:Type*}(μ:M)(S:Ω → GLocal d I A):Prop :=
  ∀ x n (ε:ℝ≥0∞),0 < ε → ∃ m,n ≤ m∧gDeficit μ S x m < ε

def gPairMass (μ:M)(P:Ω → GProtocol d X Y A)(x:X)(y:Y)(n:ℕ)(a b:A):ℝ≥0∞ :=
  tapeEventMass μ (fun ω w => (P ω).alice.output x n w=some a ∧
    (P ω).bob.output y n ((gMap (P ω) x y).apply n w)=some b)

variable [Fintype X][Fintype Y][Fintype A]

def gTarget (π:X → Y → Equiv.Perm A)(x:X)(y:Y)(a b:A):ℝ≥0∞ :=
  @ite ℝ≥0∞ (b=π x y a) (Classical.propDecidable (b=π x y a))
    (1/(Fintype.card A:ℝ≥0∞)) 0

/-- Literal exact uniform permutation law, including arbitrary ordinary
tapes and unbounded-in-advance almost-sure finite local stopping. -/
def gTapeExact (μ:M)(P:Ω → GProtocol d X Y A)(π:X → Y → Equiv.Perm A):Prop :=
  gTapeAS μ (fun ω => (P ω).alice) ∧
  gTapeAS μ (fun ω => (P ω).bob) ∧
  ∀ x y a b,(⨆ n,gPairMass μ P x y n a b)=gTarget π x y a b

end
end CommonMonodromy

namespace CommonMonodromy
open SameOrderBox MeasureTheory
open scoped ENNReal
noncomputable section

variable {q:ℕ}[NeZero q]{X Y A:Type}
variable [Fintype X][Fintype Y][Fintype A][Nonempty A]

def StopsBy {Ω:Type}(P:Ω → GProtocol (constantSizes q) X Y A)(n:ℕ):Prop :=
  (∀ o x (w:History (constantSizes q) n),gHalt (P o).alice x n w)∧
  (∀ o y (w:History (constantSizes q) n),gHalt (P o).bob y n w)

def uniformOuter (A:Type)[Fintype A]:OuterMeasure A :=
  ((Fintype.card A:ℝ≥0∞)⁻¹) • OuterMeasure.sum OuterMeasure.dirac

end
end CommonMonodromy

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
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

/-- The common fixed definite order obstruction, including arbitrary
ordinary probability tapes, adaptive local inputs and a.s. finite
without a uniformly bounded stopping time. -/
theorem common_fixed_order_modular (d : ℕ→ℕ) [∀ j, NeZero (d j)]
    (e : ℕ) [NeZero e] {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (hμ : μ Set.univ=1) (hd : ∀ j,2≤d j) :
    (∃ P : Ω→SameOrderBox.Protocol d e, SameOrderBox.TapeExact μ P) ↔
      ∃ n,e∣SameOrderBox.capacity d n := by sorry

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
        (CommonMonodromy.monodromy (CommonMonodromy.normalize π x0 y0)) := by sorry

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
      μ Set.univ=1 ∧ CommonMonodromy.gTapeExact μ P π) := by sorry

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
            (SameOrderBox.targetLaw e x y))) := by sorry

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
      (3*(∑' j : ℕ,(1/4:ℝ)^j)=4) := by sorry

end
end CausalBoxRegistry
