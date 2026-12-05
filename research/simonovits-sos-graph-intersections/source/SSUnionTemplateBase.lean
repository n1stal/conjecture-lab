module
public import SSGraphBase
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Option

@[expose] public section
namespace SSGraphIntersections.UnionCounterexample
open Finset
open scoped Classical

def label {N s:ℕ} (A:Fin N→Finset (Fin s)) (i j:Fin N) : Finset (Fin s) := A i∩A j

def labelEdge {N s:ℕ} (A:Fin N→Finset (Fin s)) (e:Edge N) : Finset (Fin s) :=
  label A e.1 e.2

def edgeEnds {N:ℕ} (e:Edge N) : Finset (Fin N) := {e.1,e.2}

def Matching8 {N:ℕ} (W:Finset (Edge N)) : Prop :=
  Valid W ∧ W.card=8 ∧ ∀e∈W,∀f∈W,e≠f→Disjoint (edgeEnds e) (edgeEnds f)

/-- Exact integer forms of the five witness-density conditions. -/
structure DensityTemplate (N s:ℕ) (A:Fin N→Finset (Fin s)):Prop where
  row : ∀i,49*s≤100*(A i).card ∧ 100*(A i).card≤51*s
  pair : ∀i j,i≠j→24*s≤100*(label A i j).card ∧ 100*(label A i j).card≤26*s
  overlap : ∀i j u v,i≠j→u≠v→edge i j≠edge u v→
    100*((label A i j)∩label A u v).card≤14*s
  spread : ∀ W:Finset (Edge N),Matching8 W→85*s≤100*(W.biUnion (labelEdge A)).card
  star : ∀i(T:Finset (Fin N)),T.card=8→i∉T→
    100*((A i)\(T.biUnion (label A i))).card≤s

def MonoLabelFamily {N s:ℕ} (A:Fin N→Finset (Fin s)) (col:Edge N→Bool) (b:Bool)
    (F:Finset (Finset (Fin s))) : Prop :=
  ∀ B∈F,∀D∈F,B≠D→∃i j,i≠j∧col (edge i j)=b∧B∩D=label A i j

lemma label_comm {N s:ℕ} (A:Fin N→Finset (Fin s)) (i j:Fin N) :
    label A i j=label A j i := inter_comm _ _

lemma labelEdge_edge {N s:ℕ} (A:Fin N→Finset (Fin s)) (i j:Fin N) :
    labelEdge A (edge i j)=label A i j := by
  rcases le_total i j with hl|hr
  · rw [edge_of_le hl]
    rfl
  · rw [edge_comm i j,edge_of_le hr]
    exact label_comm A j i

lemma edgeEnds_card {N:ℕ} {e:Edge N} (he:e.1<e.2) : (edgeEnds e).card=2 := by
  simp [edgeEnds,he.ne]

/-- Distinct witness labels are incomparable, not just pairwise different. -/
lemma label_antichain {N s:ℕ} {A:Fin N→Finset (Fin s)}
    (hs:0<s) (hd:DensityTemplate N s A) {i j u v:Fin N}
    (hij:i≠j) (huv:u≠v) (hsub:label A i j⊆label A u v) :
    edge i j=edge u v := by
  by_contra hne
  have hl:=(hd.pair i j hij).1
  have hh:=hd.overlap i j u v hij huv hne
  rw [Finset.inter_eq_left.mpr hsub] at hh
  omega

lemma label_eq_of_edge {N s:ℕ} (A:Fin N→Finset (Fin s))
    {i j u v:Fin N} (h:edge i j=edge u v) : label A i j=label A u v := by
  rw [←labelEdge_edge A i j,←labelEdge_edge A u v,h]

lemma label_inter_eq {N s:ℕ} {A:Fin N→Finset (Fin s)}
    (hs:0<s) (hd:DensityTemplate N s A)
    {col:Edge N→Bool} {b:Bool} {F:Finset (Finset (Fin s))}
    (hF:MonoLabelFamily A col b F) {B D:Finset (Fin s)}
    (hB:B∈F) (hD:D∈F) (hne:B≠D) {i j:Fin N} (hij:i≠j)
    (hL:label A i j⊆B) (hR:label A i j⊆D) :
    B∩D=label A i j := by
  obtain ⟨u,v,huv,_,he⟩:=hF B hB D hD hne
  have hsub : label A i j⊆label A u v := by
    rw [←he]
    exact Finset.subset_inter hL hR
  exact he.trans (label_eq_of_edge A (label_antichain hs hd hij huv hsub)).symm

end SSGraphIntersections.UnionCounterexample
