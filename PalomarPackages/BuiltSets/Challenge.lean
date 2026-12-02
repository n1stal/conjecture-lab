module
public import Mathlib.Order.Preorder.Finite
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Finset.Lattice.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Image
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.Hom.Basic
@[expose] public section
namespace BuiltSets
open Finset
variable {L:Type} [Lattice L] [OrderBot L] [DecidableEq L]

/-- Maximal members of G below x (the building factors of x). -/
noncomputable def factors (G:Finset L) (x:L):Finset L :=by
  classical exact G.filter (fun y=>y≤x ∧ ∀z∈G,y≤z→z≤x→z=y)

/-- The canonical join map from the product of lower intervals of the
factors of x to [⊥,x] has inverse given by coordinatewise meets. -/
def Decomp (x:L) (F:Finset L) : Prop :=
  (∀ f∈F,f≤x) ∧
  (∀ z≤x,F.sup (fun f=>z⊓f)=z) ∧
  (∀ p:L→L,(∀f∈F,p f≤f)→∀ f∈F,(F.sup p)⊓f=p f)

/-- Building-set factorization; the inverse identities are equivalent to
the canonical product-of-intervals order isomorphism. -/
def Building (G:Finset L) : Prop :=
  ⊥∉G ∧ ∀ x:L,Decomp x (factors G x)

/-- Source Lemma 3.15: flag nested-set complex iff every antichain of size
at least two whose join lies in G has a pair whose join lies in G. -/
def Flag (G:Finset L):Prop :=
  ∀ S:Finset L,S⊆G→(∀ u∈S,∀ v∈S,u≠v→¬u≤v)→2≤S.card→
    S.sup id∈G→∃u∈S,∃v∈S,u≠v ∧ u⊔v∈G

def OverlapClosed (G:Finset L):Prop :=
  ∀ a∈G,∀b∈G,a⊓b≠⊥→a⊔b∈G

def BuildingJoin (G H J:Finset L):Prop :=
  Building J ∧ G⊆J ∧ H⊆J ∧ ∀ K:Finset L,Building K→G⊆K→H⊆K→J⊆K


/-- Complete building sets on a Boolean matroid are precisely prefix-closed
for some ordering of the elements (source Example 3.7). The permutation
records the rank in the chosen total order. -/
def CompleteBoolean {n:ℕ} (G:Finset (Finset (Fin n))):Prop :=
  ∃ e:Fin n≃Fin n,∀s∈G,∀k:Fin (n+1),
    (s.filter (fun a=> (e a).val<k.val)).Nonempty→
      s.filter (fun a=> (e a).val<k.val)∈G


/-- Every finite lattice has an ambient building-set join of two flag
building sets, and that join is flag. -/
theorem flag_ambient_join_closed {L:Type} [Lattice L] [OrderBot L] [DecidableEq L] [Fintype L]
    (G H:Finset L) (hG:Building G) (hH:Building H) (hfG:Flag G) (hfH:Flag H) :
    ∃ J, BuildingJoin G H J ∧ Flag J := by sorry

/-- Flag building sets need not be closed under ambient meets, already
on the Boolean matroid of rank three. -/
theorem flag_ambient_meet_failure :
    ∃ G H:Finset (Finset (Fin 3)),
      Building G ∧ Building H ∧ Flag G ∧ Flag H ∧ Building (G∩H) ∧ ¬Flag (G∩H) := by sorry

/-- Complete building sets need not be closed under ambient meets. -/
theorem complete_ambient_meet_failure :
    ∃ G H:Finset (Finset (Fin 3)),
      Building G ∧ Building H ∧ CompleteBoolean G ∧ CompleteBoolean H ∧ Building (G∩H) ∧ ¬CompleteBoolean (G∩H) := by sorry

/-- Complete building sets need not be closed under ambient joins. -/
theorem complete_ambient_join_failure :
    ∃ G H J:Finset (Finset (Fin 4)),
      Building G ∧ Building H ∧ CompleteBoolean G ∧ CompleteBoolean H ∧ BuildingJoin G H J ∧ ¬CompleteBoolean J := by sorry

/-- The complete-building-set poset need not even have an intrinsic join
for two of its elements. -/
theorem complete_intrinsic_join_failure :
    ∃ G H:Finset (Finset (Fin 4)),
      Building G ∧ Building H ∧ CompleteBoolean G ∧ CompleteBoolean H ∧
      ¬ ∃ J:Finset (Finset (Fin 4)), Building J ∧ CompleteBoolean J ∧ G⊆J ∧ H⊆J ∧
        ∀ K:Finset (Finset (Fin 4)), Building K→CompleteBoolean K→G⊆K→H⊆K→J⊆K := by sorry


end BuiltSets
