module
public import FajtPair
@[expose] public section
namespace Fajtlowicz
open scoped BigOperators
universe fajtU
variable {V:Type fajtU} [hF : Fintype V] [hD : DecidableEq V]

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

theorem block_degree_identity (G:SimpleGraph V) [hG : DecidableRel G.Adj] {S:Finset V} {a:V}
    (ha:a∈S) (hno:∀b∉S,¬G.Adj a b) :
    degree G a+(pairNon G S a).card+1=S.card := by
  let E:=Finset.univ.filter (G.Adj a)
  have hE : E=(S.erase a).filter (G.Adj a) := by
    ext b
    simp only [E,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_erase]
    constructor
    · intro h
      have hb:b∈S := by by_contra h; exact hno b h ‹G.Adj a b›
      have hba:b≠a := fun he=>G.irrefl (he ▸ h)
      exact ⟨⟨hba,hb⟩,h⟩
    · exact fun h=>h.2
  have hp : pairNon G S a=(S.erase a).filter (fun b=>¬G.Adj a b) := by
    ext b
    simp only [pairNon,Finset.mem_filter,Finset.mem_erase]
    tauto
  unfold degree
  rw [show (Finset.univ.filter (G.Adj a))=E by rfl,hE,hp]
  have h := Finset.card_filter_add_card_filter_not (s:=S.erase a) (G.Adj a)
  rw [Finset.card_erase_of_mem ha] at h
  have := Finset.card_pos.mpr (show S.Nonempty from ⟨a,ha⟩)
  omega

end Fajtlowicz
