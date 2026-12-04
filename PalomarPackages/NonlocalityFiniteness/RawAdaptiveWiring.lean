module
public import Mathlib.Algebra.BigOperators.Field
public import ResourceTree
public import Mathlib.Data.List.Find
public import Mathlib.Data.Finset.Insert
public import Mathlib.Tactic.FieldSimp
@[expose] public section
noncomputable section
set_option linter.style.haveILetI false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false

open scoped BigOperators
namespace FiniteQuantumNoUnit
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false

theorem LocalTree.eval_norm {L X U O:Type} [Fintype U] [Fintype O] [DecidableEq O]
    (m:L→X→U→ℝ) (hn:∀ r x,∑ u,m r x u=1) (t:LocalTree L X U O) :
    ∑ o,t.eval m o=1 := by
  induction t with
  | leaf a =>
    simp [LocalTree.eval]
  | query r x children ih =>
    simp_rw [LocalTree.eval]
    rw [Finset.sum_comm]
    simp_rw [←Finset.mul_sum,ih,mul_one]
    exact hn r x

/-- Replace each label of a used independent copy by its resource type. -/
def LocalTree.relabel {C L X U O:Type}(r:C→L) :
    LocalTree C X U O → LocalTree L X U O
  | .leaf a => .leaf a
  | .query c x children => .query (r c) x (fun u => (children u).relabel r)

theorem LocalTree.eval_relabel {C L X U O:Type}
    [Fintype U] [DecidableEq O] (r:C→L) (m:L→X→U→ℝ)
    (t:LocalTree C X U O) (a:O) :
    (t.relabel r).eval m a = t.eval (fun c=>m (r c)) a := by
  induction t with
  | leaf o => rfl
  | query c x children ih =>
    simp only [LocalTree.relabel,LocalTree.eval,ih]

/-- Each labelled copy may be queried at most once on a local path. -/
def LocalTree.fresh {C X U O:Type} [DecidableEq C] :
    LocalTree C X U O → Finset C → Prop
  | .leaf _, _ => True
  | .query c _ children, seen =>
    c∉seen ∧ ∀ u,(children u).fresh (insert c seen)

abbrev History (C X U:Type) := List (C×X×U)

/-- Bob's conditional branch law when Alice has completed her entire
local labelled transcript. Histories with a zero mass outcome are
irrelevant; choose the normalized unconditional marginal there.
A label never used by Alice has its unconditional Bob marginal. -/
def conditionalBob {C L X Y U V:Type} [DecidableEq C] [Fintype U] [Fintype V]
    (S:L→NSBehavior X Y U V) (r:C→L)
    (hist:History C X U) (c:C) (y:Y) (b:V) : ℝ :=
  match hist.find? (fun k=>decide (k.1=c)) with
  | none => (S (r c)).right y b
  | some k =>
      if (S (r c)).left k.2.1 k.2.2=0 then (S (r c)).right y b
      else (S (r c)).prob k.2.1 y k.2.2 b / (S (r c)).left k.2.1 k.2.2

theorem conditionalBob_norm {C L X Y U V:Type}
    [DecidableEq C] [Fintype U] [Fintype V] (S:L→NSBehavior X Y U V)
    (r:C→L) (hist:History C X U) (c:C) (y:Y) :
    ∑ b,conditionalBob S r hist c y b=1 := by
  unfold conditionalBob
  cases h:hist.find? (fun k=>decide (k.1=c)) with
  | none =>
    simp only [h]
    exact (S (r c)).right_norm y
  | some k =>
    simp only [h]
    by_cases hz:(S (r c)).left k.2.1 k.2.2=0
    · simp only [ite_eq_left hz]
      exact (S (r c)).right_norm y
    · simp only [ite_eq_right hz]
      rw [←Finset.sum_div,(S (r c)).left_mass,div_self hz]

/-- Exact Alice-first law of two finite adaptive independently supplied
local labelled trees. This is the ordinary raw joint resource
probability, obtained by drawing Alice's transcript marginal and then
Bob's responses from the corresponding box conditional probabilities.
The opposite query-order product-law argument is in PROOF.md §1;
no common query order is imposed on these two trees. -/
def jointTree {C X Y U V A B:Type} [Fintype U] [Fintype V]
    [DecidableEq A] [DecidableEq B]
    (mA:C→X→U→ℝ) (mB:History C X U→C→Y→V→ℝ)
    (bob:LocalTree C Y V B) :
    LocalTree C X U A → History C X U → A → B → ℝ
  | .leaf out, hist, a, b =>
      if out=a then bob.eval (mB hist) b else 0
  | .query c x children, hist, a, b =>
      ∑ u,mA c x u*jointTree mA mB bob (children u) ((c,x,u)::hist) a b

theorem jointTree_left {C X Y U V A B:Type}
    [Fintype U] [Fintype V] [Fintype B] [DecidableEq A] [DecidableEq B]
    (mA:C→X→U→ℝ) (mB:History C X U→C→Y→V→ℝ)
    (hn:∀ hist c y,∑ v,mB hist c y v=1)
    (bob:LocalTree C Y V B) (alice:LocalTree C X U A) :
    ∀ hist a,(∑ b,jointTree mA mB bob alice hist a b)=alice.eval mA a := by
  induction alice with
  | leaf out =>
    intro hist a
    by_cases he:out=a
    · simp only [jointTree,LocalTree.eval,ite_eq_left he]
      exact LocalTree.eval_norm (mB hist) (hn hist) bob
    · simp [jointTree,LocalTree.eval,he]
  | query c x children ih =>
    intro hist a
    simp_rw [jointTree,LocalTree.eval]
    rw [Finset.sum_comm]
    simp_rw [←Finset.mul_sum,ih]

/-- Raw independent-finite-copy wiring. Labels identify particular
copies; both parties choose their own finite adaptive local query trees.
No repeated query to a local end is allowed. Neither party knows the
other's input or history. -/
structure RawWiring (C L X Y U V G O:Type) [DecidableEq C] where
  resource : C→L
  alice : G→LocalTree C X U O
  bob : G→LocalTree C Y V O
  alice_fresh : ∀ g,(alice g).fresh ∅
  bob_fresh : ∀ h,(bob h).fresh ∅

def RawWiring.prob {C L X Y U V G O:Type}
    [DecidableEq C] [Fintype U] [Fintype V] [DecidableEq O]
    (S:L→NSBehavior X Y U V) (W:RawWiring C L X Y U V G O)
    (g h:G)(a b:O) : ℝ :=
  jointTree (fun c=>(S (W.resource c)).left)
    (conditionalBob S W.resource) (W.bob h) (W.alice g) [] a b

/-- Every actual raw wiring with its full nonsignalling output table
belongs to the enlarged model excluded by the main theorem.
This proves the actual local marginal inclusion, rather than assuming
that ring-valued probabilities arise in every arbitrary wiring. -/
theorem raw_compatible {C L X Y U V G O:Type}
    [DecidableEq C] [Fintype U] [Fintype V] [Fintype O] [DecidableEq O]
    (S:L→NSBehavior X Y U V) (W:RawWiring C L X Y U V G O)
    (P:NSBehavior G G O O)
    (hprob:∀ g h a b,P.prob g h a b=W.prob S g h a b)
    [Inhabited G] :
    LocalTreeCompatible S P := by
  refine ⟨⟨fun g=>(W.alice g).relabel W.resource,?_⟩⟩
  intro g a
  calc
    P.left g a = ∑ b,P.prob g default a b := (P.left_mass g default a).symm
    _ = ∑ b,W.prob S g default a b := by simp_rw [hprob]
    _ = (W.alice g).eval (fun c=>(S (W.resource c)).left) a := by
      unfold RawWiring.prob
      exact jointTree_left _ _ (conditionalBob_norm S W.resource) _ _ [] a
    _ = ((W.alice g).relabel W.resource).eval (fun r=>(S r).left) a :=
      (LocalTree.eval_relabel W.resource (fun r=>(S r).left) (W.alice g) a).symm

#print axioms conditionalBob_norm
#print axioms jointTree_left
#print axioms raw_compatible
end FiniteQuantumNoUnit

