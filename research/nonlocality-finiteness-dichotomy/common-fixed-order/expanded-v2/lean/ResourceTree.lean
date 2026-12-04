module
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.RingTheory.FiniteType
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false

open scoped BigOperators
namespace FiniteQuantumNoUnit
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false

/-- Honest finite-input, finite-output bipartite nonsignalling table.
The two marginal functions are part of the data, with their exact laws. -/
structure NSBehavior (X Y U V : Type) [Fintype U] [Fintype V] where
  prob : X → Y → U → V → ℝ
  left : X → U → ℝ
  right : Y → V → ℝ
  nonneg : ∀ x y a b, 0 ≤ prob x y a b
  left_mass : ∀ x y a, (∑ b, prob x y a b) = left x a
  right_mass : ∀ x y b, (∑ a, prob x y a b) = right y b
  left_norm : ∀ x, (∑ a, left x a) = 1
  right_norm : ∀ y, (∑ b, right y b) = 1

/-- A finite local adaptive decision tree, with the resource type and
local input chosen at each internal node. Each actual use is an
independent fresh copy, so its branch law is the local marginal law.
The tree may repeat a resource type and choose inputs adaptively. -/
inductive LocalTree (L X U O : Type) where
  | leaf (o : O)
  | query (resource : L) (input : X) (children : U → LocalTree L X U O)

/-- Marginal outcome law of a deterministic finite tree, from the
actual single-party probabilities of the supplied NS resources. -/
def LocalTree.eval {L X U O : Type} [Fintype U] [DecidableEq O]
    (m : L → X → U → ℝ) : LocalTree L X U O → O → ℝ
  | .leaf out, o => if out = o then 1 else 0
  | .query r x children, o =>
      ∑ u, m r x u * (children u).eval m o

lemma LocalTree.eval_mem {L X U O : Type} [Fintype U] [DecidableEq O]
    (A : Subalgebra ℤ ℝ) (m : L → X → U → ℝ)
    (hm : ∀ r x u, m r x u ∈ A) (t : LocalTree L X U O) :
    ∀ o, t.eval m o ∈ A := by
  induction t with
  | leaf out =>
    intro o
    by_cases h : out = o <;> simp [LocalTree.eval,h,A.zero_mem,A.one_mem]
  | query r x children ih =>
    intro o
    rw [LocalTree.eval]
    exact A.sum_mem (fun u _ => A.mul_mem (hm r x u) (ih u o))

/-- A finite family of finite-alphabet resources generates a finite-type
integer subalgebra of the reals. Only Alice's actual marginals are needed. -/
def marginalRing {L X Y U V : Type} [Fintype U] [Fintype V]
    (S : L → NSBehavior X Y U V) : Subalgebra ℤ ℝ :=
  Algebra.adjoin ℤ (Set.range fun k : L × X × U =>
    (S k.1).left k.2.1 k.2.2)

theorem member_marginalRing {L X Y U V : Type} [Fintype U] [Fintype V]
    (S : L → NSBehavior X Y U V) (r:L) (x:X) (u:U) :
    (S r).left x u ∈ marginalRing S := by
  exact Algebra.subset_adjoin ⟨(r,x,u),rfl⟩

theorem finiteType_marginalRing {L X Y U V : Type}
    [Finite L] [Finite X] [Fintype U] [Fintype V]
    (S : L → NSBehavior X Y U V) :
    Algebra.FiniteType ℤ (marginalRing S) := by
  unfold marginalRing
  exact Algebra.FiniteType.adjoin_of_finite (R:=ℤ) (Set.finite_range _)

/-- A deterministic effective full NS behaviour whose Alice marginal
is literally the terminal law of finite local queries to the supplied
resources. This deliberately permits arbitrary Bob-side behaviour
consistent with the actual NS table; it is a SUPERSET of all actual finite
independent-box wirings. Thus an impossibility here is stronger.
The padding/product-law proof of inclusion is in PROOF.md §1. -/
structure LocalTreeCompatible {L X Y U V G O : Type}
    [Fintype U] [Fintype V] [Fintype O] [DecidableEq O]
    (S : L → NSBehavior X Y U V) (P : NSBehavior G G O O) : Prop where
  exists_tree :
    ∃ t : G → LocalTree L X U O,
      ∀ g o, P.left g o = (t g).eval (fun r => (S r).left) o

theorem effective_marginal_mem {L X Y U V G O : Type}
    [Fintype U] [Fintype V] [Fintype O] [DecidableEq O]
    {S : L → NSBehavior X Y U V} {P : NSBehavior G G O O}
    (hP : LocalTreeCompatible S P) (g:G) (o:O) :
    P.left g o ∈ marginalRing S := by
  obtain ⟨t,ht⟩ := hP.exists_tree
  rw [ht]
  exact LocalTree.eval_mem (marginalRing S) (fun r => (S r).left)
    (member_marginalRing S) (t g) o

/-- Finite convex mixtures of deterministic finite local trees.
For any bounded finite budget and finite scenario, even arbitrarily
distributed ordinary coins group into finitely many deterministic trees. -/
structure TreeMixture {L X Y U V G O K : Type}
    [Fintype U] [Fintype V] [Fintype O] [DecidableEq O] [Fintype K]
    (S : L → NSBehavior X Y U V) where
  comp : K → NSBehavior G G O O
  compatible : ∀ k, LocalTreeCompatible S (comp k)
  weight : K → ℝ
  weight_nonneg : ∀ k, 0 ≤ weight k
  weight_norm : ∑ k, weight k = 1

def TreeMixture.prob {L X Y U V G O K : Type}
    [Fintype U] [Fintype V] [Fintype O] [DecidableEq O] [Fintype K]
    {S : L → NSBehavior X Y U V}
    (M : @TreeMixture L X Y U V G O K _ _ _ _ _ S)
    (g h:G) (a b:O) : ℝ :=
  ∑ k, M.weight k * (M.comp k).prob g h a b

theorem TreeMixture.some_positive {L X Y U V G O K : Type}
    [Fintype U] [Fintype V] [Fintype O] [DecidableEq O] [Fintype K]
    {S : L → NSBehavior X Y U V}
    (M : @TreeMixture L X Y U V G O K _ _ _ _ _ S) :
    ∃ k, 0 < M.weight k := by
  classical
  by_contra! h
  have hz (k:K) : M.weight k = 0 := le_antisymm (h k) (M.weight_nonneg k)
  simpa only [hz,Finset.sum_const_zero,zero_ne_one] using M.weight_norm

theorem TreeMixture.component_zero {L X Y U V G O K : Type}
    [Fintype U] [Fintype V] [Fintype O] [DecidableEq O] [Fintype K]
    {S : L → NSBehavior X Y U V}
    (M : @TreeMixture L X Y U V G O K _ _ _ _ _ S)
    (k:K) (hk : 0 < M.weight k) (g h:G) (a b:O)
    (hz : M.prob g h a b = 0) :
    (M.comp k).prob g h a b = 0 := by
  classical
  have hle : M.weight k * (M.comp k).prob g h a b ≤ M.prob g h a b := by
    unfold TreeMixture.prob
    exact Finset.single_le_sum
      (fun j _ => mul_nonneg (M.weight_nonneg j) ((M.comp j).nonneg g h a b))
      (Finset.mem_univ k)
  have h0 : M.weight k * (M.comp k).prob g h a b = 0 :=
    le_antisymm (hz ▸ hle) (mul_nonneg (M.weight_nonneg k) ((M.comp k).nonneg g h a b))
  exact (mul_eq_zero.mp h0).resolve_left (ne_of_gt hk)

#print axioms finiteType_marginalRing
#print axioms effective_marginal_mem
#print axioms TreeMixture.component_zero
end FiniteQuantumNoUnit

