module
public import TDProbability
@[expose] public section
namespace TotalAnnihilation
open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {V : Type*} [LinearOrder V]

def leafCount (S:Finset V)(E:Finset (V×V))(v:V): ℕ :=
  ((nbr S E v).filter (fun x=>deg S E x=1)).card

def leaves (S:Finset V)(E:Finset (V×V)) : Finset V := S.filter (fun x=>deg S E x=1)
def supports (S:Finset V)(E:Finset (V×V)): Finset V := S.filter (fun x=>0<leafCount S E x)
def freeVerts (S:Finset V)(E:Finset (V×V)): Finset V := S\(leaves S E∪supports S E)

theorem leafCount_le (S:Finset V)(E:Finset (V×V))(v:V):leafCount S E v≤deg S E v:=
  card_filter_le _ _

theorem leafCount_pos_iff {S:Finset V}{E:Finset (V×V)}(h:GraphValid S E)(v:V):
    0<leafCount S E v ↔ ∃x,Adj E v x∧deg S E x=1:=by
  unfold leafCount
  rw[card_pos]
  simp [Finset.Nonempty,nbr_mem h]

theorem support_nonleaf {S:Finset V}{E:Finset (V×V)}(h:Good S E){v:V}(hv:v∈supports S E):
    2≤deg S E v:=by
  obtain ⟨x,ha,hx⟩:=(leafCount_pos_iff h.1 v).1 (mem_filter.mp hv).2
  have hh:=h.2.2 _ _ ha
  omega

theorem support_disjoint {S:Finset V}{E:Finset (V×V)}(h:Good S E):
    Disjoint (leaves S E) (supports S E):=by
  apply disjoint_left.mpr
  intro v hl hp
  have ha:deg S E v=1:=(mem_filter.mp hl).2
  have hb:=support_nonleaf h hp
  omega

theorem leaves_dom_support {S:Finset V}{E:Finset (V×V)}(h:Good S E){v:V}(hv:v∈leaves S E):
    ∃u∈supports S E,Adj E v u:=by
  obtain ⟨u,hu,ha⟩:=deg_pos_iff.1 (h.2.1 _ (mem_filter.mp hv).1)
  exact ⟨u,mem_filter.mpr ⟨hu,(leafCount_pos_iff h.1 u).2 ⟨v,adj_symm ha,(mem_filter.mp hv).2⟩⟩,ha⟩

theorem leafCount_sum {S:Finset V}{E:Finset (V×V)}(_h:Good S E):
    ∑v∈S,leafCount S E v=(leaves S E).card:=by
  unfold leafCount
  simp_rw[nbr,card_filter, sum_filter]
  rw[sum_comm]
  have he:∀x∈S,(∑v∈S,if Adj E v x then (if deg S E x=1 then 1 else 0) else 0)=
      if deg S E x=1 then (1:ℕ) else 0:=by
    intro x hx
    by_cases hd:deg S E x=1
    · simp only[hd,ite_eq_left rfl]
      rw[←sum_filter]
      have hh:(S.filter (fun v=>Adj E v x))=nbr S E x:=by
        ext v
        simp only[nbr,mem_filter]
        exact and_congr_right (fun _=>⟨adj_symm,adj_symm⟩)
      rw[hh,sum_const]
      simp only[ite_true,nsmul_eq_mul,mul_one,Nat.cast_id]
      exact hd
    · simp[hd]
  rw[sum_congr rfl he]
  exact (card_filter _ _).symm

def colorAt (S:Finset V)(f:↥S→Fin 3)(v:V):Fin 3:=
  if h:v∈S then f ⟨v,h⟩ else 1

def chosenRandom (S:Finset V)(E:Finset (V×V))(f:↥S→Fin 3):Finset V :=
  (freeVerts S E).filter (fun v=>colorAt S f v=0)

def chosenFirst (S:Finset V)(E:Finset (V×V))(f:↥S→Fin 3):Finset V :=
  supports S E∪chosenRandom S E f

def uncovered (S:Finset V)(E:Finset (V×V))(f:↥S→Fin 3):Finset V :=
  S.filter (fun x=>Disjoint (nbr S E x) (chosenFirst S E f))

theorem chosenFirst_subset (S:Finset V)(E:Finset (V×V))(f:↥S→Fin 3):chosenFirst S E f⊆S:=by
  unfold chosenFirst chosenRandom
  exact union_subset (filter_subset _ _) (subset_trans (filter_subset _ _) sdiff_subset)

theorem uncovered_nonleaf {S:Finset V}{E:Finset (V×V)}(h:Good S E)(f:↥S→Fin 3):
    uncovered S E f⊆S\leaves S E:=by
  intro v hv
  obtain ⟨hv,hd⟩:=mem_filter.mp hv
  refine mem_sdiff.mpr ⟨hv,?_⟩
  intro hl
  obtain ⟨u,hu,ha⟩:=leaves_dom_support h hl
  exact disjoint_left.mp hd ((nbr_mem h.1 _ _).2 ha) (mem_union_left _ hu)

theorem fill_uncovered {S:Finset V}{E:Finset (V×V)}(h:Good S E)(f:↥S→Fin 3):
    ∃D:Finset V,TD S E D ∧ D.card≤(chosenFirst S E f).card+(uncovered S E f).card:=by
  classical
  let U:=uncovered S E f
  have hn:∀v:↥U,∃u∈S,Adj E v.val u:=fun v=>deg_pos_iff.1 (h.2.1 _ (mem_filter.mp v.property).1)
  choose g hg hg' using hn
  let T:Finset V:=U.attach.image g
  refine ⟨chosenFirst S E f∪T,⟨union_subset (chosenFirst_subset S E f) ?_,?_⟩,?_⟩
  · intro v hv
    obtain ⟨x,hx,rfl⟩:=mem_image.mp hv
    exact hg x
  · intro v hv
    by_cases hu:v∈U
    · refine ⟨g ⟨v,hu⟩,mem_union_right _ (mem_image.mpr ⟨⟨v,hu⟩,mem_attach _ _,rfl⟩),hg' ⟨v,hu⟩⟩
    · have hx:¬Disjoint (nbr S E v) (chosenFirst S E f):=fun hd=>hu (mem_filter.mpr ⟨hv,hd⟩)
      obtain ⟨u,hu,hc⟩:=not_disjoint_iff.mp hx
      exact ⟨u,mem_union_left _ hc,(nbr_mem h.1 _ _).1 hu⟩
  · have hT:T.card≤U.card:=by
      unfold T
      exact (card_image_le.trans (by simp))
    exact (card_union_le _ _).trans (Nat.add_le_add_left hT _)
end TotalAnnihilation
