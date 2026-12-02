module
public import CycleGeometry
public import WangModel
@[expose] public section
namespace WangRegular
open SimpleGraph Finset
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {V:Type*} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]

def cycleNeighbors {v:V} (p:G.Walk v v) (m:ℕ) (x:V):Finset (Fin (2*m+1)) :=
  univ.filter fun i=>G.Adj (cycleVertex G p i) x

lemma cycle_neighbors_le_two {v:V} (p:G.Walk v v) {m:ℕ}
    (hl:p.length=2*m+1) (hm:NoShortOddWalk G p.length) (hm2:2≤m) (x:V):
    (cycleNeighbors G p m x).card≤2:=by
  classical
  let S:=cycleNeighbors G p m x
  by_contra hh
  have hc:2<S.card:=by change ¬(S.card≤2) at hh;omega
  obtain ⟨i,hi⟩:=card_pos.mp (by omega : 0<S.card)
  have he:(S.erase i).card=S.card-1:=card_erase_of_mem hi
  obtain ⟨j,hj⟩:=card_pos.mp (by omega : 0<(S.erase i).card)
  have he':((S.erase i).erase j).card=(S.erase i).card-1:=card_erase_of_mem hj
  obtain ⟨k,hk⟩:=card_pos.mp (by omega : 0<((S.erase i).erase j).card)
  have hj':j∈S ∧ j≠i:=⟨mem_of_mem_erase hj,ne_of_mem_erase hj⟩
  have hk':k∈S ∧ k≠i ∧ k≠j:=⟨mem_of_mem_erase (mem_of_mem_erase hk),
     ne_of_mem_erase (mem_of_mem_erase hk),ne_of_mem_erase hk⟩
  have H:∀a∈S,∀b∈S,a≠b→cycDist a b=2:=by
    intro a ha b hb hn
    apply cycle_neighbor_distance_two G p hl hm hm2 a b hn x
    · exact (mem_filter.mp ha).2
    · exact (mem_filter.mp hb).2
  exact cycle_no_three i j k (H _ hi _ hj'.1 hj'.2.symm)
    (H _ hi _ hk'.1 hk'.2.1.symm) (H _ hj'.1 _ hk'.1 hk'.2.2.symm)

def cycleNeighborSet {v:V} (p:G.Walk v v) (m:ℕ):Finset V:=
  univ.filter fun x=> (cycleNeighbors G p m x).Nonempty

lemma cycle_neighbors_sum {v:V} (p:G.Walk v v) (m d:ℕ) (hr:∀x:V,G.degree x=d):
    ∑x:V,(cycleNeighbors G p m x).card=(2*m+1)*d:=by
  classical
  have hx:∀x:V,(cycleNeighbors G p m x).card=
      ∑i:Fin (2*m+1),if G.Adj (cycleVertex G p i) x then 1 else 0:=by
    intro x
    rw [←sum_filter]
    simp [cycleNeighbors]
  simp only [hx]
  rw [sum_comm]
  have hi:∀i:Fin (2*m+1),(∑x:V,if G.Adj (cycleVertex G p i) x then 1 else 0)=d:=by
    intro i
    rw [←sum_filter,←SimpleGraph.neighborFinset_eq_filter]
    simp [hr]
  simp [hi]

lemma cycle_neighbor_card {v:V} (p:G.Walk v v) {m d:ℕ}
    (hl:p.length=2*m+1) (hm:NoShortOddWalk G p.length) (hm2:2≤m)
    (hr:∀x:V,G.degree x=d):
    (2*m+1)*d≤2*(cycleNeighborSet G p m).card:=by
  rw [←cycle_neighbors_sum G p m d hr]
  have H:∀x:V,(cycleNeighbors G p m x).card ≤ (if x∈cycleNeighborSet G p m then 2 else 0):=by
    intro x
    split_ifs with hx
    · exact cycle_neighbors_le_two G p hl hm hm2 x
    · have he:(cycleNeighbors G p m x)=∅:=by
        by_contra hh
        exact hx (mem_filter.mpr ⟨mem_univ _,Finset.nonempty_iff_ne_empty.mpr hh⟩)
      simp [he]
  calc
    _≤∑x:V,if x∈cycleNeighborSet G p m then 2 else 0:=sum_le_sum (fun x _=>H x)
    _=_:=by rw [←sum_filter];simp [mul_comm]

#print axioms cycle_neighbor_card
end
end WangRegular
