module
public import QCyclicReconstruction
public import MCyclicReconstruction
@[expose] public section
namespace FulcherCoord
open Module Submodule Matroid Set Classical QMatroidConnectivity
noncomputable section
variable {F E:Type*} [hF:Field F] [hE:Fintype E]

def coord (S:Set E) : Submodule F (E→F) := Pi.spanSubset F S

def CoordinateCorresponds (r:Submodule F (E→F)→ℕ) (M:Matroid E) : Prop :=
  M.E=Set.univ ∧
    (∀ S,MCyclicFlat M S→QCyclicFlat r (coord (F:=F) S) ∧ r (coord S)=mrank M S) ∧
    (∀ A,QCyclicFlat r A→∃ S,MCyclicFlat M S ∧ A=coord (F:=F) S ∧ r A=mrank M S)

theorem coord_dim (S:Set E):dim (coord (F:=F) S)=S.ncard := Pi.dim_spanSubset

theorem coord_inter (S T:Set E):coord (F:=F) (S∩T)=coord S⊓coord T:=by
  ext v
  simp only [coord,Submodule.mem_inf,Pi.mem_spanSubset_iff,mem_inter_iff]
  constructor
  · intro h; exact ⟨fun i hi=>h i (fun h'=>hi h'.1),fun i hi=>h i (fun h'=>hi h'.2)⟩
  · rintro ⟨h1,h2⟩ i hi
    by_cases hs:i∈S
    · exact h2 i (fun ht=>hi ⟨hs,ht⟩)
    · exact h1 i hs

theorem coord_mono : Monotone (coord (F:=F) (E:=E)) := by
  intro S T h x hx
  rw [coord,Pi.mem_spanSubset_iff] at hx ⊢
  exact fun i hi=>hx i (fun hs=>hi (h hs))

theorem correspond_bound (r:Submodule F (E→F)→ℕ) (hr:QRank r) (M:Matroid E)
    (h:CoordinateCorresponds r M) (S:Set E) : r (coord S)=mrank M S := by
  obtain ⟨Z,hZ,hmin⟩:=(matroid_cyclic_reconstruction M h.1 S).1
  obtain ⟨hZq,hRank⟩:=h.2.1 Z hZ
  have hbound:=rank_le_flat_gap hr (coord S) (coord Z)
  rw [←coord_inter,coord_dim,coord_dim,hRank,←hmin] at hbound
  obtain ⟨A,hA,hc⟩:=(qrank_cyclic_reconstruction hr (coord S)).1
  obtain ⟨T,hT,hAT,hRank2⟩:=h.2.2 A hA
  have hmat:=mrank_le_card_gap M S T
  rw [hRank2,hAT,←coord_inter,coord_dim,coord_dim] at hc
  omega

theorem coordinate_reconstruction (r:Submodule F (E→F)→ℕ) (hr:QRank r) (M:Matroid E)
    (h:CoordinateCorresponds r M) (U:Submodule F (E→F)) :
    (∃ S:Set E,r U=mrank M S+(dim U-dim (U⊓coord S))) ∧
      ∀ S:Set E,r U≤mrank M S+(dim U-dim (U⊓coord S)) := by
  refine ⟨?_,?_⟩
  · obtain ⟨A,hA,hEq⟩:=(qrank_cyclic_reconstruction hr U).1
    obtain ⟨S,hS,hAS,hRank⟩:=h.2.2 A hA
    refine ⟨S,?_⟩
    rw [hRank,hAS] at hEq
    exact hEq
  · intro S
    rw [←correspond_bound r hr M h S]
    exact rank_le_flat_gap hr U (coord S)

#print axioms coordinate_reconstruction
#print axioms correspond_bound
end
end FulcherCoord
