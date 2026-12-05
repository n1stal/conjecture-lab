module
public import FSSFactorReconstruct
public import FSSProduct
public import Mathlib.Tactic.Ring
@[expose] public section
namespace FSS1986
open Finset
open scoped Classical

def FourShape {V:Fin 4→Type*} [∀i,Fintype (V i)]
    [∀i,DecidableEq (V i)] (F:Finset (Word V)) : Prop :=
  ∃ H:Finset (V 0⊕V 2→Bool),∃ G:Finset (V 1⊕V 3→Bool),
    ComplementSelector H∧ComplementSelector G∧
    ∀w,w∈F↔pairWord 0 2 w∈H∧pairWord 1 3 w∈G

def fourEquiv {V:Fin 4→Type*} :
    Word V≃((V 0⊕V 2→Bool)×(V 1⊕V 3→Bool)) where
  toFun w := (pairWord 0 2 w,pairWord 1 3 w)
  invFun p := fun i => match i with
    | ⟨0,_⟩ => fun v=>p.1 (Sum.inl v)
    | ⟨1,_⟩ => fun v=>p.2 (Sum.inl v)
    | ⟨2,_⟩ => fun v=>p.1 (Sum.inr v)
    | ⟨3,_⟩ => fun v=>p.2 (Sum.inr v)
    | ⟨k+4,h⟩ => False.elim (by omega)

  left_inv w := by funext i v; fin_cases i <;> rfl
  right_inv p := by
    apply Prod.ext <;> funext v <;> cases v <;> rfl

private theorem even_run_member (s:Fin 4) :
    ∃i∈run s 2,i=0∨i=2 := by
  fin_cases s
  · exact ⟨0,run_self_mem _ (by omega),Or.inl rfl⟩
  · exact ⟨2,mem_run.mpr ⟨1,by omega,by decide⟩,Or.inr rfl⟩
  · exact ⟨2,run_self_mem _ (by omega),Or.inr rfl⟩
  · exact ⟨0,mem_run.mpr ⟨1,by omega,by decide⟩,Or.inl rfl⟩

private theorem odd_run_member (s:Fin 4) :
    ∃i∈run s 2,i=1∨i=3 := by
  fin_cases s
  · exact ⟨1,mem_run.mpr ⟨1,by omega,by decide⟩,Or.inl rfl⟩
  · exact ⟨1,run_self_mem _ (by omega),Or.inl rfl⟩
  · exact ⟨3,mem_run.mpr ⟨1,by omega,by decide⟩,Or.inr rfl⟩
  · exact ⟨3,run_self_mem _ (by omega),Or.inr rfl⟩

private theorem four_adjacent_pair {i j:Fin 4} (he:i=0∨i=2) (ho:j=1∨j=3) :
    ∃s:Fin 4,run s 2={i,j} := by
  rcases he with rfl|rfl <;> rcases ho with rfl|rfl
  · refine ⟨0,?_⟩
    ext v; fin_cases v <;> decide
  · refine ⟨3,?_⟩
    ext v; fin_cases v <;> decide
  · refine ⟨1,?_⟩
    ext v; fin_cases v <;> decide
  · refine ⟨2,?_⟩
    ext v; fin_cases v <;> decide

private theorem four_product_card {V:Fin 4→Type*} [∀i,Fintype (V i)]
    [∀i,DecidableEq (V i)]
    {H:Finset (V 0⊕V 2→Bool)} {G:Finset (V 1⊕V 3→Bool)}
    (hH:ComplementSelector H) (hG:ComplementSelector G) :
    (H.product G).card*2^2=Fintype.card (Word V) := by
  change (H×ˢG).card*2^2=Fintype.card (Word V)
  rw [card_product,Fintype.card_congr (fourEquiv (V:=V)),Fintype.card_prod,
    Fintype.card_fun,Fintype.card_fun,Fintype.card_bool]
  have hcH:=selector_card_twice hH
  have hcG:=selector_card_twice hG
  calc
    H.card*G.card*2^2=(2*H.card)*(2*G.card) := by ring
    _ = _ := by rw [hcH,hcG]

theorem four_of_cyclic_max {V:Fin 4→Type*} [∀i,Fintype (V i)]
    [∀i,DecidableEq (V i)] (head:∀i,V i)
    {F:Finset (Word V)} (hF:CyclicMax 2 F) : FourShape F := by
  classical
  let A:=F.image (pairWord (V:=V) 0 2)
  let B:=F.image (pairWord (V:=V) 1 3)
  have hA:∀u∈A,compWord u∉A := by
    intro u hu hcu
    obtain ⟨w,hw,hwe⟩:=mem_image.mp hu
    obtain ⟨v,hv,hve⟩:=mem_image.mp hcu
    have hp:pairWord (V:=V) 0 2 v=compWord (pairWord 0 2 w) := by rw [hwe,hve]
    have hc: v 0=compWord (w 0)∧v 2=compWord (w 2) :=
      (pairWord_comp_iff w v).mp hp
    obtain ⟨s,hs⟩:=hF.1 w hw v hv
    obtain ⟨i,hi,he⟩:=even_run_member s
    obtain ⟨z,hz⟩:=hs i hi
    rcases he with rfl|rfl
    · have hh:=congrFun hc.1 z
      rw [hh] at hz
      cases w 0 z <;> simp_all [compWord]
    · have hh:=congrFun hc.2 z
      rw [hh] at hz
      cases w 2 z <;> simp_all [compWord]
  have hB:∀u∈B,compWord u∉B := by
    intro u hu hcu
    obtain ⟨w,hw,hwe⟩:=mem_image.mp hu
    obtain ⟨v,hv,hve⟩:=mem_image.mp hcu
    have hp:pairWord (V:=V) 1 3 v=compWord (pairWord 1 3 w) := by rw [hwe,hve]
    have hc: v 1=compWord (w 1)∧v 3=compWord (w 3) :=
      (pairWord_comp_iff w v).mp hp
    obtain ⟨s,hs⟩:=hF.1 w hw v hv
    obtain ⟨i,hi,he⟩:=odd_run_member s
    obtain ⟨z,hz⟩:=hs i hi
    rcases he with rfl|rfl
    · have hh:=congrFun hc.1 z
      rw [hh] at hz
      cases w 1 z <;> simp_all [compWord]
    · have hh:=congrFun hc.2 z
      rw [hh] at hz
      cases w 3 z <;> simp_all [compWord]
  obtain ⟨H,hH,hAs⟩:=extend_selector (Sum.inl (head 0)) A hA
  obtain ⟨G,hG,hBs⟩:=extend_selector (Sum.inl (head 1)) B hB
  have hsub:F.map (fourEquiv (V:=V)).toEmbedding⊆H.product G := by
    intro p hp
    obtain ⟨w,hw,rfl⟩:=mem_map.mp hp
    exact mem_product.mpr ⟨hAs (mem_image.mpr ⟨w,hw,rfl⟩),
      hBs (mem_image.mpr ⟨w,hw,rfl⟩)⟩
  have hcard : (F.map (fourEquiv (V:=V)).toEmbedding).card=(H.product G).card := by
    rw [card_map]
    apply Nat.eq_of_mul_eq_mul_right (by decide:0<2^2)
    rw [hF.2,four_product_card hH hG]
  have heq:F.map (fourEquiv (V:=V)).toEmbedding=H.product G :=
    eq_of_subset_of_card_le hsub hcard.ge
  refine ⟨H,G,hH,hG,?_⟩
  intro w
  have hmem : w∈F↔fourEquiv (V:=V) w∈F.map (fourEquiv (V:=V)).toEmbedding := by
    simp
  rw [hmem,heq]
  change fourEquiv w∈H×ˢG ↔ _
  rw [mem_product]
  rfl

theorem cyclic_max_of_four {V:Fin 4→Type*} [∀i,Fintype (V i)]
    [∀i,DecidableEq (V i)] {F:Finset (Word V)} (hF:FourShape F) : CyclicMax 2 F := by
  classical
  obtain ⟨H,G,hH,hG,hMem⟩:=hF
  refine ⟨?_,?_⟩
  · intro w hw u hu
    have hw':pairWord 0 2 w∈H∧pairWord 1 3 w∈G:=(hMem w).mp hw
    have hu':pairWord 0 2 u∈H∧pairWord 1 3 u∈G:=(hMem u).mp hu
    have he:∃i:Fin 4,(i=0∨i=2)∧blockAgree w u i := by
      obtain ⟨v,_,hv⟩:=selector_some_essential_agreement hH hw'.1 hu'.1
      cases v with
      | inl v=>exact ⟨0,Or.inl rfl,⟨v,hv⟩⟩
      | inr v=>exact ⟨2,Or.inr rfl,⟨v,hv⟩⟩
    have ho:∃j:Fin 4,(j=1∨j=3)∧blockAgree w u j := by
      obtain ⟨v,_,hv⟩:=selector_some_essential_agreement hG hw'.2 hu'.2
      cases v with
      | inl v=>exact ⟨1,Or.inl rfl,⟨v,hv⟩⟩
      | inr v=>exact ⟨3,Or.inr rfl,⟨v,hv⟩⟩
    obtain ⟨i,hi,hia⟩:=he
    obtain ⟨j,hj,hja⟩:=ho
    obtain ⟨s,hs⟩:=four_adjacent_pair hi hj
    refine ⟨s,?_⟩
    intro a ha
    rw [hs] at ha
    rcases mem_insert.mp ha with rfl|hh
    · exact hia
    · obtain rfl:=mem_singleton.mp hh
      exact hja
  · have heq:F.map (fourEquiv (V:=V)).toEmbedding=H.product G := by
      ext p
      constructor
      · intro hp
        obtain ⟨w,hw,rfl⟩:=mem_map.mp hp
        exact mem_product.mpr ((hMem w).mp hw)
      · intro hp
        refine mem_map.mpr ⟨(fourEquiv (V:=V)).symm p,?_,
          (fourEquiv (V:=V)).apply_symm_apply p⟩
        apply (hMem _).mpr
        have he:fourEquiv (V:=V) ((fourEquiv (V:=V)).symm p)=p:=
          (fourEquiv (V:=V)).apply_symm_apply p
        have h0:=congrArg Prod.fst he
        have h1:=congrArg Prod.snd he
        change pairWord 0 2 ((fourEquiv (V:=V)).symm p)=p.1 at h0
        change pairWord 1 3 ((fourEquiv (V:=V)).symm p)=p.2 at h1
        rw [h0,h1]
        exact mem_product.mp hp
    have hc:=congrArg Finset.card heq
    rw [card_map] at hc
    rw [hc,four_product_card hH hG]

theorem cyclic_max_iff_four {V:Fin 4→Type*} [∀i,Fintype (V i)]
    [∀i,DecidableEq (V i)] (head:∀i,V i) {F:Finset (Word V)} :
    CyclicMax 2 F↔FourShape F :=
  ⟨four_of_cyclic_max head,cyclic_max_of_four⟩

end FSS1986
