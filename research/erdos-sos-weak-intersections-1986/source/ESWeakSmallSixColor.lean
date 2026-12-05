module
public import ESWeakSixSmallNative
public import Mathlib.Data.Fintype.EquivFin
@[expose] public section
namespace ErdosSos1986
open Finset
open scoped Classical

/-- K4-freeness is unchanged when relabeling and adding isolated vertices. -/
theorem graphK4Free_map {α β:Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    (j:α↪β) (G:Finset (Finset α)) (hk:GraphK4Free G) :
    GraphK4Free (G.image (fun s=>s.map j)) := by
  classical
  intro K hK
  by_contra hn
  push_neg at hn
  have hall (u:β) (hu:u∈K) : ∃ a:α,j a=u := by
    obtain ⟨v,hv,hvu⟩:=K.exists_mem_ne (by omega) u
    obtain ⟨E,_,he⟩:=mem_image.mp (hn u hu v hv hvu.symm)
    have hum:u∈E.map j := by rw [he]; simp
    obtain ⟨a,_,ha⟩:=mem_map.mp hum
    exact ⟨a,ha⟩
  let L : Finset α := univ.filter (fun a=>j a∈K)
  have heq : L.map j=K := by
    ext v
    constructor
    · intro h
      obtain ⟨a,ha,rfl⟩:=mem_map.mp h
      exact (mem_filter.mp ha).2
    · intro h
      obtain ⟨a,rfl⟩:=hall v h
      exact mem_map.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
  have hcount:L.card=4 := by rw [←card_map j,heq,hK]
  obtain ⟨u,hu,v,hv,hne,hno⟩:=hk L hcount
  have huv:=hn (j u) (mem_filter.mp hu).2 (j v) (mem_filter.mp hv).2
    (fun h=>hne (j.injective h))
  obtain ⟨E,hE,hm⟩:=mem_image.mp huv
  have hs : E.map j=({u,v}:Finset α).map j := by simpa using hm
  exact hno ((map_injective j hs) ▸ hE)

theorem six_small_colorable {α:Type*} [Fintype α] [DecidableEq α]
    (G:Finset (Finset α)) (hs:Fintype.card α≤6) (_hu:Uniform 2 G)
    (he:G.card≤9) (hk:GraphK4Free G) : GraphColorable 3 G := by
  classical
  obtain ⟨j:α↪Fin 6⟩:=Function.Embedding.nonempty_of_card_le (show Fintype.card α≤Fintype.card (Fin 6) by simpa using hs)
  let H:=G.image (fun s=>s.map j)
  obtain ⟨c,hc⟩:=six_native_color (G:=H) (graphK4Free_map j G hk) (card_image_le.trans he)
  refine ⟨fun u=>c (j u),?_⟩
  intro u v huv huvG
  apply hc (j u) (j v) (fun h=>huv (j.injective h))
  exact mem_image.mpr ⟨{u,v},huvG,by simp⟩
end ErdosSos1986
#print axioms ErdosSos1986.six_small_colorable
