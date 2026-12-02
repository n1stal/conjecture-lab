module

public import OboudiRecovery
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

@[expose] public section

namespace Oboudi
open Finset
set_option linter.unusedSectionVars false
variable {V:Type*} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]

theorem connected_no_isolates (hC:G.Connected) (hn:2≤Fintype.card V) : NoIsolates G := by
 intro v
 have h : ∃ w:V,w≠v := by
   by_contra hh
   push Not at hh
   have H : (Finset.univ:Finset V).card≤1 := Finset.card_le_one.mpr (by intro x hx y hy; rw [hh x,hh y])
   rw [card_univ] at H; omega
 obtain ⟨w,hw⟩:=h
 have hN := (hC v w).nonempty_neighborSet_left hw.symm
 exact hN

theorem connected_no_leaf_adj (hC:G.Connected) (hn:3≤Fintype.card V) : NoLeafAdj G := by
 intro u v hu hv ha
 have huv:=G.ne_of_adj ha
 have hU : ∀ w, G.Adj u w→w=v := by
   intro w hw
   rw [leafOwner_unique G u hu hw,leafOwner_unique G u hu ha]
 have hV : ∀ w, G.Adj v w→w=u := by
   intro w hw
   rw [leafOwner_unique G v hv hw,leafOwner_unique G v hv (G.adj_symm ha)]
 have hall : ∀ w:V,w=u ∨ w=v := by
   intro w
   have hr:=hC u w
   rw [SimpleGraph.reachable_iff_reflTransGen] at hr
   induction hr with
   | refl => exact Or.inl rfl
   | tail hxy hyz ih =>
     rcases ih with hx|hx
     · rw [hx] at hyz
       exact Or.inr (hU _ hyz)
     · rw [hx] at hyz
       exact Or.inl (hV _ hyz)
 have hs:(Finset.univ:Finset V)⊆{u,v} := by
   intro w hw
   simpa using hall w
 have hc: Fintype.card V≤2 := by
   have h:=Finset.card_le_card hs
   rw [card_univ] at h
   exact h.trans Finset.card_le_two
 omega

section Split
variable (s:Set V) [DecidablePred (fun v=>v∈s)] [Fintype ↑s] [Fintype ↑sᶜ]

def merge (A:Finset ↑s) (B:Finset ↑sᶜ) : Finset V :=
 A.map (Function.Embedding.subtype _) ∪ B.map (Function.Embedding.subtype _)

theorem merge_mem_left {A:Finset ↑s} {B:Finset ↑sᶜ} {x:↑s} :
 x.val∈merge s A B ↔ x∈A := by
 constructor
 · intro hx
   rcases mem_union.mp hx with h|h
   · obtain ⟨y,hy,he⟩:=mem_map.mp h
     exact (Subtype.ext he) ▸ hy
   · obtain ⟨y,hy,he⟩:=mem_map.mp h
     have hyv:y.val=x.val := he
     have hh:y.val∈s := hyv.symm ▸ x.property
     exact False.elim (y.property hh)
 · intro hx
   exact mem_union.mpr (Or.inl (mem_map.mpr ⟨x,hx,rfl⟩))

theorem merge_mem_right {A:Finset ↑s} {B:Finset ↑sᶜ} {x:↑sᶜ} :
 x.val∈merge s A B ↔ x∈B := by
 constructor
 · intro hx
   rcases mem_union.mp hx with h|h
   · obtain ⟨y,hy,he⟩:=mem_map.mp h
     exact False.elim (x.property (he ▸ y.property))
   · obtain ⟨y,hy,he⟩:=mem_map.mp h
     exact (Subtype.ext he) ▸ hy
 · intro hx
   exact mem_union.mpr (Or.inr (mem_map.mpr ⟨x,hx,rfl⟩))

theorem merge_card (A:Finset ↑s) (B:Finset ↑sᶜ) :
 (merge s A B).card=A.card+B.card := by
 unfold merge
 rw [card_union_of_disjoint,card_map,card_map]
 rw [Finset.disjoint_left]
 intro x hx hy
 have h1:=Finset.map_subtype_subset A hx
 have h2:=Finset.map_subtype_subset B hy
 exact h2 h1

theorem merge_injective : Function.Injective (fun p:Finset ↑s×Finset ↑sᶜ => merge s p.1 p.2) := by
 intro p q he
 change merge s p.1 p.2=merge s q.1 q.2 at he
 apply Prod.ext
 · ext x
   rw [←merge_mem_left s (B:=p.2),←merge_mem_left s (B:=q.2)]
   rw [he]
 · ext x
   rw [←merge_mem_right s (A:=p.1),←merge_mem_right s (A:=q.1)]
   rw [he]

theorem merge_split (C:Finset V) :
 merge s (C.subtype (fun v=>v∈s)) (C.subtype (fun v=>v∈sᶜ))=C := by
 unfold merge
 rw [Finset.subtype_map,Finset.subtype_map]
 ext v
 by_cases h:v∈s <;> simp [h]

theorem dom_merge_iff (hCross:∀ x∈s,∀ y∉s,¬G.Adj x y)
 (A:Finset ↑s) (B:Finset ↑sᶜ) :
 Dom G (merge s A B) ↔ Dom (G.induce s) A ∧ Dom (G.induce sᶜ) B := by
 constructor
 · intro hD
   constructor
   · intro x
     rcases hD x.val with hx|⟨y,hy,ha⟩
     · exact Or.inl ((merge_mem_left s).mp hx)
     · have hyS:y∈s := by by_contra hn; exact hCross x.val x.property y hn ha
       exact Or.inr ⟨⟨y,hyS⟩,(merge_mem_left s).mp hy,ha⟩
   · intro x
     rcases hD x.val with hx|⟨y,hy,ha⟩
     · exact Or.inl ((merge_mem_right s).mp hx)
     · have hyS:y∉s := by intro hn; exact hCross y hn x.val x.property (G.adj_symm ha)
       exact Or.inr ⟨⟨y,hyS⟩,(merge_mem_right s).mp hy,ha⟩
 · rintro ⟨hA,hB⟩ x
   by_cases hx:x∈s
   · rcases hA ⟨x,hx⟩ with h|⟨y,hy,ha⟩
     · exact Or.inl ((merge_mem_left s (B:=B)).mpr h)
     · exact Or.inr ⟨y.val,(merge_mem_left s (B:=B)).mpr hy,ha⟩
   · rcases hB ⟨x,hx⟩ with h|⟨y,hy,ha⟩
     · exact Or.inl ((merge_mem_right s (A:=A)).mpr h)
     · exact Or.inr ⟨y.val,(merge_mem_right s (A:=A)).mpr hy,ha⟩

theorem D_split (hCross:∀ x∈s,∀ y∉s,¬G.Adj x y)
 [DecidableRel (G.induce s).Adj] [DecidableRel (G.induce sᶜ).Adj] :
 D G=D (G.induce s)*D (G.induce sᶜ) := by
 have him : ((domSets (G.induce s)).product (domSets (G.induce sᶜ))).image
   (fun p=>merge s p.1 p.2)=domSets G := by
   ext C
   constructor
   · intro h
     obtain ⟨⟨A,B⟩,hp,rfl⟩:=mem_image.mp h
     have ⟨hA,hB⟩:=mem_product.mp hp
     apply (mem_domSets G).mpr
     exact (dom_merge_iff G s hCross A B).mpr ⟨(mem_domSets _).mp hA,(mem_domSets _).mp hB⟩
   · intro hc
     let A:=C.subtype (fun v=>v∈s)
     let B:=C.subtype (fun v=>v∈sᶜ)
     have he:merge s A B=C:=merge_split s C
     have hd:Dom G (merge s A B) := he.symm ▸ (mem_domSets G).mp hc
     have hh := (dom_merge_iff G s hCross A B).mp hd
     exact mem_image.mpr ⟨(A,B),mem_product.mpr ⟨(mem_domSets _).mpr hh.1,(mem_domSets _).mpr hh.2⟩,he⟩
 unfold D
 rw [←him,Finset.sum_image (merge_injective s).injOn]
 calc
   _ = ∑ A∈domSets (G.induce s), ∑ B∈domSets (G.induce sᶜ), (Polynomial.X:Polynomial ℤ)^(merge s A B).card :=
     Finset.sum_product _ _ (fun p => (Polynomial.X:Polynomial ℤ)^(merge s p.1 p.2).card)
   _ = _ := by
     rw [Finset.sum_mul]
     apply Finset.sum_congr rfl
     intro A hA
     rw [Finset.mul_sum]
     apply Finset.sum_congr rfl
     intro B hB
     rw [merge_card,pow_add]

end Split

theorem D_component_dvd (C:G.ConnectedComponent)
 [DecidablePred (fun v=>v∈C.supp)] [Fintype ↑C.supp] [Fintype ↑C.suppᶜ]
 [DecidableRel (G.induce C.supp).Adj] [DecidableRel (G.induce C.suppᶜ).Adj] :
 D (G.induce C.supp) ∣ D G := by
 have hc : ∀ x∈C.supp,∀ y∉C.supp,¬G.Adj x y := by
   intro x hx y hy ha
   exact hy ((C.mem_supp_congr_adj ha).mp hx)
 exact ⟨D (G.induce C.suppᶜ),D_split G C.supp hc⟩

end Oboudi
#print axioms Oboudi.D_component_dvd
