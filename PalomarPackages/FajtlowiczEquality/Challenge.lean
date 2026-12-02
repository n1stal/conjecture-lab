module
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Card
@[expose] public section
namespace Fajtlowicz
open scoped BigOperators
universe fajtU
variable {V:Type fajtU} [hF : Fintype V] [hD : DecidableEq V]

def Independent (G:SimpleGraph V) (U:Finset V) : Prop :=
  ∀ u∈U,∀ v∈U,¬G.Adj u v

def Clique (G:SimpleGraph V) (U:Finset V) : Prop :=
  ∀ u∈U,∀ v∈U,u≠v→G.Adj u v

def MaxInd (G:SimpleGraph V) (U:Finset V) : Prop :=
  Independent G U ∧ ∀ S:Finset V,Independent G S→S.card≤U.card

def degree (G:SimpleGraph V) [hG : DecidableRel G.Adj] (v:V) : ℕ :=
  (Finset.univ.filter fun x=>G.Adj v x).card

noncomputable def alpha (G:SimpleGraph V) : ℕ := by
  classical
  exact ((Finset.univ:Finset (Finset V)).filter (Independent G)).sup Finset.card

noncomputable def omega (G:SimpleGraph V) : ℕ := by
  classical
  exact ((Finset.univ:Finset (Finset V)).filter (Clique G)).sup Finset.card

def maxDegree (G:SimpleGraph V) [hG : DecidableRel G.Adj] : ℕ :=
  Finset.univ.sup (degree G)

/-- Equality in the independence-number bound, in exact integer form. -/
def Tight (G:SimpleGraph V) [hG : DecidableRel G.Adj] : Prop :=
  alpha G*(maxDegree G+omega G+1)=2*Fintype.card V

def pairNon (G:SimpleGraph V) [hG : DecidableRel G.Adj] (P:Finset V) (a:V) : Finset V :=
  P.filter fun b=>b≠a∧¬G.Adj a b

/-- A genuine disjoint-union partition of a finite simple graph. -/
structure GraphPartition (G:SimpleGraph V) (P:Finset (Finset V)) : Prop where
  cover : P.biUnion id=Finset.univ
  disjoint : (P:Set (Finset V)).PairwiseDisjoint id
  nonempty : ∀S∈P,S.Nonempty
  noedge : ∀A∈P,∀B∈P,A≠B→∀a∈A,∀b∈B,¬G.Adj a b

/-- The graph is a union of equally sized complete graphs. -/
def CliqueFamily (G:SimpleGraph V) : Prop :=
  ∃ (P:Finset (Finset V)) (w:ℕ), 0<w ∧ GraphPartition G P ∧
    ∀ S∈P,S.card=w∧Clique G S

/-- The complement of each block is a triangle-free w-regular graph
of independence number w. The common order N is strictly greater than 2w.
The finite-set formulations of clique and independent maxima are exact. -/
def PairFamily (G:SimpleGraph V) [hG : DecidableRel G.Adj] : Prop :=
  ∃ (P:Finset (Finset V)) (N w:ℕ), 0<w ∧ 2*w<N ∧ GraphPartition G P ∧
    ∀ S∈P, S.card=N ∧ (∀ a∈S,(pairNon G S a).card=w) ∧
    (∀ I:Finset V,I⊆S→Independent G I→I.card≤2) ∧
    (∃ I:Finset V,I⊆S∧Independent G I∧I.card=2) ∧
    (∀ C:Finset V,C⊆S→Clique G C→C.card≤w) ∧
    (∃ C:Finset V,C⊆S∧Clique G C∧C.card=w)

/-- Fajtlowicz's equality cases, in disjoint-union form. -/
def Classified (G:SimpleGraph V) [hG : DecidableRel G.Adj] : Prop :=
  CliqueFamily G∨PairFamily G

variable [hN : Nonempty V]

theorem fajtlowicz_equality_classification (G:SimpleGraph V) [hG : DecidableRel G.Adj] :
    Tight G ↔ Classified G := by sorry

end Fajtlowicz
