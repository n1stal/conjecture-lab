module
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.Combinatorics.Matroid.Circuit
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.LinearMap
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Coset.Card
@[expose] public section
noncomputable section
open Set Submodule BigOperators Module
namespace DeterminantalKneser
set_option linter.unusedSectionVars false

section StabilizerModel
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

noncomputable instance quotientFintype (H : AddSubgroup G) : Fintype (G ⧸ H) := Fintype.ofFinite _
noncomputable instance quotientDecEq (H : AddSubgroup G) : DecidableEq (G ⧸ H) := Classical.decEq _
noncomputable instance subgroupFintype (H : AddSubgroup G) : Fintype H := Fintype.ofFinite _

def weightStab (S : Finset G) : AddSubgroup G where
  carrier := {h | ∀ s:G, s∈S ↔ h+s∈S}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb s
    exact (hb s).trans (by simpa [add_assoc] using ha (b+s))
  neg_mem' := by
    intro a ha s
    exact (by simpa using (ha (-a+s)).symm)

end StabilizerModel

section MatroidModel
variable {K E G : Type*} [Field K] [Fintype E] [DecidableEq E]
variable [AddCommGroup G] [Fintype G] [DecidableEq G] {r:ℕ}

def MatrixRepresents (M : Matroid E) (v : E→Fin r→K) : Prop :=
  M.E=Set.univ ∧ ∀ X:Set E, M.Indep X ↔ LinearIndepOn K v X

def matroidBaseSums (M : Matroid E) (w:E→G) : Finset G := by
  classical
  exact Finset.univ.filter (fun s=> ∃ B : Finset E, M.IsBase (B:Set E) ∧ ∑ e∈B,w e=s)

def cosetRankSum (M : Matroid E) (w:E→G) (H:AddSubgroup G) : ℕ :=
  ∑ q : G⧸H, (M.eRk {e : E | (QuotientAddGroup.mk' H) (w e)=q}).toNat

/-- Schrijver–Seymour (1990), finite-group representable case. -/
theorem schrijver_seymour_representable (M:Matroid E) (v:E→Fin r→K) (w:E→G)
    (h:MatrixRepresents M v) (hV:span K (range v)=⊤)
    (hcard:(Fintype.card G:K)≠0) :
    let S := matroidBaseSums M w
    let H := weightStab S
    Nat.card H * (1 + cosetRankSum M w H - M.eRank.toNat) ≤ S.card := by
  sorry

end MatroidModel

section ArbitraryGroupModel
open Finset
variable {E G:Type*} [Fintype E] [DecidableEq E] [AddCommGroup G] [DecidableEq G]

/-- Finite set of basis sums for finite ground and *arbitrary* label group. -/
def anyBaseSums (M:Matroid E)(w:E→G):Finset G:=by
  classical
  exact ((univ:Finset (Finset E)).filter fun B:Finset E=>M.IsBase (B:Set E)).image (fun B=>∑ e∈B,w e)

/-- The actual nonempty inverse images of quotient cosets. This is a finite
family of subsets of the finite ground set, even when G is infinite. -/
def weightClass (w:E→G)(H:AddSubgroup G)(e:E):Finset E:=by
  classical
  exact
  univ.filter fun x=>w x-w e∈H

def activeClasses (w:E→G)(H:AddSubgroup G):Finset (Finset E):=
  univ.image (weightClass w H)

def activeRankSum (M:Matroid E)(w:E→G)(H:AddSubgroup G):ℕ:=
  ∑ A∈activeClasses w H,(M.eRk (A:Set E)).toNat


end ArbitraryGroupModel

section ArbitraryGroupTheorem
variable {K E G : Type*} [Field K] [CharZero K] [Fintype E] [DecidableEq E]
variable [AddCommGroup G] [DecidableEq G] {r:ℕ}

/-- Schrijver–Seymour's exact stabilizer bound for all finite matroids
representable over a characteristic-zero field, and arbitrary abelian
label groups. Only nonempty label cosets contribute to activeRankSum. -/
theorem schrijver_seymour_representable_any_group
    (M:Matroid E) (v:E→Fin r→K) (w:E→G)
    (h:MatrixRepresents M v) (hV:span K (range v)=⊤) :
    let S := anyBaseSums M w
    let H := weightStab S
    Nat.card H * (1 + activeRankSum M w H - M.eRank.toNat) ≤ S.card := by
  sorry

end ArbitraryGroupTheorem

open SimpleGraph
section GraphModel
variable {V E G:Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable [AddCommGroup G] [Fintype G] [DecidableEq G]
def edgeGraph (s t:E→V) (A:Set E) : SimpleGraph V where
  Adj x y := x≠y ∧ ∃e∈A,(s e=x ∧ t e=y)∨(s e=y ∧ t e=x)
  symm := ⟨by
    intro x y h
    obtain ⟨hne,e,he,h⟩:=h
    exact ⟨hne.symm,e,he,h.symm⟩⟩
  loopless := ⟨fun _ h=>h.1 rfl⟩
def EndpointSpanningTree (s t:E→V) (T:Finset E) : Prop :=
  (edgeGraph s t (T:Set E)).Connected ∧ T.card+1=Fintype.card V
def vertexPConnected (G:SimpleGraph V) (p:ℕ) : Prop :=
  p<Fintype.card V ∧ ∀D:Set V,D.ncard<p→(G.induce Dᶜ).Connected

theorem schrijver_seymour_graph_12 (s t:E→V) (w:E→G)
    (hPC:vertexPConnected (edgeGraph s t (univ:Set E)) (Fintype.card G))
    (hdiv:Fintype.card G∣(Fintype.card V-1)) :
    ∃ T:Finset E,EndpointSpanningTree s t T ∧ ∑ e∈T,w e=0 := by
  sorry

theorem schrijver_seymour_graph_13 (s t:E→V) (w:E→G)
    (hmod:∀ A:Finset E,∃ T:Finset E,EndpointSpanningTree s t T ∧ Fintype.card G∣(T∩A).card) :
    ∃ T:Finset E,EndpointSpanningTree s t T ∧ ∑ e∈T,w e=0 := by
  sorry

theorem schrijver_seymour_graph_14 (s t:E→V) (p:ℕ) (hp:0<p) (w:E→ZMod p)
    (hn:∀ T:Finset E,EndpointSpanningTree s t T→∑ e∈T,w e≠0) :
    ∃ w':E→ZMod p,(∀ e,w' e=0∨w' e=1) ∧
      ∀ T:Finset E,EndpointSpanningTree s t T→∑ e∈T,w' e≠0 := by
  sorry

end GraphModel

section MatroidModel
variable {K E G : Type*} [Field K] [CharZero K] [Fintype E] [DecidableEq E]
variable [AddCommGroup G] [Fintype G] [DecidableEq G] {r:ℕ}
theorem zero_base_cocircuits (M:Matroid E) (v:E→Fin r→K) (w:E→G)
    (h:MatrixRepresents M v) (hV:span K (range v)=⊤)
    (hdiv:Fintype.card G∣M.eRank.toNat)
    (hcc:∀ C:Set E,M.IsCocircuit C→∃ B:Set E,M.IsBase B ∧ B⊆C) :
    ∃ B:Finset E,M.IsBase (B:Set E) ∧ ∑ e∈B,w e=0 := by
  sorry

end MatroidModel

section LiteralSimpleGraphModel
open Finset SimpleGraph
variable {V Γ:Type*} [Fintype V] [DecidableEq V]
variable [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]
def treeMask (G T:SimpleGraph V):Finset G.edgeSet:=by
  classical
  let : Fintype G.edgeSet:=Fintype.ofFinite _
  exact univ.filter fun e=>e.val∈T.edgeSet


theorem schrijver_seymour_simple_12 (G:SimpleGraph V) [Fintype G.edgeSet] [DecidableEq G.edgeSet]
    (w:G.edgeSet→Γ) (hPC:vertexPConnected G (Fintype.card Γ))
    (hdiv:Fintype.card Γ∣(Fintype.card V-1)):
    ∃ T:SimpleGraph V,T≤G ∧ T.IsTree ∧ ∑ e∈treeMask G T,w e=0:= by
  sorry

theorem schrijver_seymour_simple_13 (G:SimpleGraph V) [Fintype G.edgeSet] [DecidableEq G.edgeSet]
    (w:G.edgeSet→Γ)
    (hmod:∀ A:Finset G.edgeSet,∃ T:SimpleGraph V,T≤G ∧ T.IsTree ∧ Fintype.card Γ∣(treeMask G T∩A).card):
    ∃ T:SimpleGraph V,T≤G ∧ T.IsTree ∧ ∑ e∈treeMask G T,w e=0:= by
  sorry

theorem schrijver_seymour_simple_14 (G:SimpleGraph V) [Fintype G.edgeSet] [DecidableEq G.edgeSet]
    (p:ℕ)(hp:0<p)(w:G.edgeSet→ZMod p)
    (hn:∀T:SimpleGraph V,T≤G→T.IsTree→∑ e∈treeMask G T,w e≠0):
    ∃w':G.edgeSet→ZMod p,(∀e,w' e=0∨w' e=1)∧
      ∀T:SimpleGraph V,T≤G→T.IsTree→∑ e∈treeMask G T,w' e≠0:= by
  sorry

end LiteralSimpleGraphModel
end DeterminantalKneser
