module
public import Mathlib.Order.Preorder.Finite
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

end BuiltSets
