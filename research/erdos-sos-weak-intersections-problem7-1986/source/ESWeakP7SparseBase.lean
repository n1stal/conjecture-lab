module
public import ESWeakP7Base
public import Mathlib.Combinatorics.Enumerative.DoubleCounting

@[expose] public section
namespace ErdosSos1986.P7
open Finset
open scoped Classical

/-- The actual three-vertex cliques in the chosen ground. -/
def triangles {α:Type*} [DecidableEq α] (G:Finset (Finset α)) (S:Finset α) : Finset (Finset α) :=
  (S.powersetCard 3).filter (fun T=>T.powersetCard 2⊆G)

lemma triangles_card {α:Type*} [DecidableEq α] (G:Finset (Finset α)) (S:Finset α):
    (triangles G S).card=triangleCount G S:=rfl

lemma mem_triangles {α:Type*} [DecidableEq α] {G:Finset (Finset α)} {S T:Finset α}:
    T∈triangles G S↔T⊆S∧T.card=3∧T.powersetCard 2⊆G:=by
  simp [triangles,mem_powersetCard,and_assoc]

lemma neighbors_subset {α:Type*} [DecidableEq α] (G:Finset (Finset α)) (S:Finset α) (v:α):
    neighbors G S v⊆S:=filter_subset _ _

lemma neighbors_mono {α:Type*} [DecidableEq α] (G:Finset (Finset α)) {S T:Finset α} (h:S⊆T) (v:α):
    neighbors G S v⊆neighbors G T v:=by
  intro x hx
  exact mem_filter.mpr ⟨h (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩

lemma neighbors_mem {α:Type*} [DecidableEq α] {G:Finset (Finset α)} {S:Finset α} {v u:α}:
    u∈neighbors G S v↔u∈S∧u≠v∧({u,v}:Finset α)∈G:=mem_filter

lemma independent_pairs {α:Type*} [DecidableEq α] {G:Finset (Finset α)} {I:Finset α}
    (hU:Uniform 2 G):Independent G I↔∀u∈I,∀v∈I,u≠v→({u,v}:Finset α)∉G:=by
  constructor
  · intro h u hu v hv _ he
    exact h _ he (insert_subset_iff.mpr ⟨hu,singleton_subset_iff.mpr hv⟩)
  · intro h E hE he
    obtain ⟨a,b,hab,rfl⟩:=card_eq_two.mp (hU E hE)
    exact h a (he (by simp)) b (he (by simp)) hab hE

/-- One exact incidence bijection, valid on an arbitrary induced ground. -/
lemma neighbor_card_incident {α:Type*} [DecidableEq α] {G:Finset (Finset α)} {S:Finset α}
    (hU:Uniform 2 G) {v:α} (hv:v∈S):
    (neighbors G S v).card=((restrictGraph G S).filter (v∈·)).card:=by
  classical
  have he:(neighbors G S v).image (fun u=>({u,v}:Finset α))=(restrictGraph G S).filter (v∈·):=by
    ext E
    constructor
    · intro hh
      obtain ⟨u,hu,rfl⟩:=mem_image.mp hh
      have h:=neighbors_mem.mp hu
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨h.2.2,insert_subset_iff.mpr ⟨h.1,singleton_subset_iff.mpr hv⟩⟩,by simp⟩
    · intro hh
      have hh' := mem_filter.mp (mem_filter.mp hh).1
      obtain ⟨u,w,huw,rfl⟩ := card_eq_two.mp (hU E hh'.1)
      rcases mem_insert.mp (mem_filter.mp hh).2 with h|h
      · subst v
        have hw:w∈S:=hh'.2 (by simp)
        exact mem_image.mpr ⟨w,neighbors_mem.mpr ⟨hw,huw.symm,by simpa [pair_comm] using hh'.1⟩,pair_comm _ _⟩
      · have h':v=w:=mem_singleton.mp h
        subst v
        exact mem_image.mpr ⟨u,neighbors_mem.mpr ⟨hh'.2 (by simp),huw,hh'.1⟩,rfl⟩
  rw [←he,card_image_of_injOn]
  intro u hu w hw h
  change ({u,v}:Finset α)={w,v} at h
  have huv: u≠v:=(neighbors_mem.mp hu).2.1
  have hh:u∈({w,v}:Finset α):=by rw [←h];simp
  rcases mem_insert.mp hh with he|he
  · exact he
  · exact (huv (mem_singleton.mp he)).elim

/-- Literal handshake identity on an arbitrary induced subset. -/
theorem neighbor_sum {α:Type*} [DecidableEq α] {G:Finset (Finset α)} (hU:Uniform 2 G) (S:Finset α):
    ∑ v∈S,(neighbors G S v).card=2*edgeCount G S:=by
  classical
  calc
    _=∑ v∈S,((restrictGraph G S).filter (v∈·)).card:=by
      apply sum_congr rfl;intro v hv;exact neighbor_card_incident hU hv
    _=∑ E∈restrictGraph G S,(S.filter (·∈E)).card:=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s:=S) (t:=restrictGraph G S) (fun v E=>v∈E)
    _=∑ E∈restrictGraph G S,2:=by
      apply sum_congr rfl
      intro E hE
      have hsub:E⊆S:=(mem_filter.mp hE).2
      have he:S.filter (·∈E)=E:=by
        ext x
        simp only [mem_filter]
        exact ⟨fun h=>h.2,fun hx=>⟨hsub hx,hx⟩⟩
      rw [he,hU E (mem_filter.mp hE).1]
    _=_:=by simp [restrictGraph,edgeCount,Nat.mul_comm]

lemma triangle_incidence_le_neighbors {α:Type*} [DecidableEq α] (G:Finset (Finset α)) (S:Finset α) (v:α):
    ((triangles G S).filter (v∈·)).card≤edgeCount G (neighbors G S v):=by
  classical
  apply card_le_card_of_injOn (fun T=>T.erase v)
  · intro T hT
    have hh:=mem_triangles.mp (mem_filter.mp hT).1
    have hv:v∈T:=(mem_filter.mp hT).2
    have hc:(T.erase v).card=2:=by rw [card_erase_of_mem hv,hh.2.1]
    refine mem_filter.mpr ⟨hh.2.2 (mem_powersetCard.mpr ⟨erase_subset _ _,hc⟩),?_⟩
    intro x hx
    have hxs:=mem_erase.mp hx
    apply neighbors_mem.mpr
    refine ⟨hh.1 hxs.2,hxs.1,hh.2.2 (mem_powersetCard.mpr ⟨?_,?_⟩)⟩
    · exact insert_subset_iff.mpr ⟨hxs.2,singleton_subset_iff.mpr hv⟩
    · simp [hxs.1]
  · intro T hT U hU he
    change T.erase v=U.erase v at he
    rw [←insert_erase (mem_filter.mp hT).2,←insert_erase (mem_filter.mp hU).2,he]

/-- Triangle incidence is paid by actual neighborhood edges. -/
theorem triangle_neighborhood_bound {α:Type*} [DecidableEq α] (G:Finset (Finset α)) (S:Finset α):
    3*triangleCount G S≤∑ v∈S,edgeCount G (neighbors G S v):=by
  classical
  have hcount:(∑v∈S,((triangles G S).filter (v∈·)).card)=3*triangleCount G S:=by
    calc
      _=∑ T∈triangles G S,(S.filter (·∈T)).card:=sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s:=S) (t:=triangles G S) (fun v T=>v∈T)
      _=∑ T∈triangles G S,3:=by
        apply sum_congr rfl
        intro T hT
        have h:=mem_triangles.mp hT
        have he:S.filter (·∈T)=T:=by
          ext x
          simp only [mem_filter]
          exact ⟨fun hh=>hh.2,fun hx=>⟨h.1 hx,hx⟩⟩
        rw [he,h.2.1]
      _=_:=by simp [triangles_card,Nat.mul_comm]
  rw [←hcount]
  exact sum_le_sum (fun v _=>triangle_incidence_le_neighbors G S v)

lemma triangles_monotone {α:Type*} [DecidableEq α] {G:Finset (Finset α)} {A B:Finset α} (h:A⊆B):
    triangles G A⊆triangles G B:=by
  intro T ht
  have hh:=mem_triangles.mp ht
  exact mem_triangles.mpr ⟨hh.1.trans h,hh.2⟩

/-- A triangle-free induced graph has independent neighborhoods. -/
lemma no_triangle_neighborhood_independent {α:Type*} [DecidableEq α] {G:Finset (Finset α)} {S:Finset α}
    (hU:Uniform 2 G) (ht:triangleCount G S=0) {v:α} (hv:v∈S):Independent G (neighbors G S v):=by
  classical
  rw [independent_pairs hU]
  intro a ha b hb hab hE
  have hna:=neighbors_mem.mp ha
  have hnb:=neighbors_mem.mp hb
  let T:Finset α:={a,b,v}
  have hT:T∈triangles G S:=by
    refine mem_triangles.mpr ⟨?_,?_,?_⟩
    · exact insert_subset_iff.mpr ⟨hna.1,insert_subset_iff.mpr ⟨hnb.1,singleton_subset_iff.mpr hv⟩⟩
    · simp [T,hab,hna.2.1,hnb.2.1]
    · intro E he
      have hh:=mem_powersetCard.mp he
      obtain ⟨x,y,hxy,rfl⟩:=card_eq_two.mp hh.2
      have hx:x=a∨x=b∨x=v:=by simpa [T] using hh.1 (by simp)
      have hy:y=a∨y=b∨y=v:=by simpa [T] using hh.1 (by simp)
      rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;>
        simp_all [pair_comm]
  have hpos:0<(triangles G S).card:=card_pos.mpr ⟨T,hT⟩
  rw [triangles_card,ht] at hpos
  omega

end ErdosSos1986.P7
#print axioms ErdosSos1986.P7.neighbor_sum
#print axioms ErdosSos1986.P7.triangle_neighborhood_bound
