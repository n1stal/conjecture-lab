module
public import FajtTypes
@[expose] public section
namespace Fajtlowicz
open scoped BigOperators
variable {V:Type*} [Fintype V] [DecidableEq V]
variable {G:SimpleGraph V} [DecidableRel G.Adj] {U:Finset V}

def anchorShared (G:SimpleGraph V) [DecidableRel G.Adj] (U:Finset V) (i j:U) : Finset V :=
  sharedClass G U i.val j.val
def anchorType (G:SimpleGraph V) [DecidableRel G.Adj] (U:Finset V) (i:U) (a:V) : Finset V :=
  sharedType G U i.val a
def anchorPrivate (G:SimpleGraph V) [DecidableRel G.Adj] (U:Finset V) (i:U) : Finset V :=
  privateClass G U i.val

theorem actual_type_capacity (hT:Tight G) (hU:MaxInd G U) (i:U) (A:Finset V) :
    (∑ j∈Finset.univ.erase i,typeCount (anchorShared G U) (anchorType G U) i j A)≤A.card := by
  classical
  let C:=privateClass G U i.val
  let J:=Finset.univ.erase i
  let P : U→Finset V := fun j=>(anchorShared G U i j).filter (fun a=>anchorType G U i a=A)
  let Q := J.biUnion P
  have hq : ∀ a∈Q,∃ j∈J,a∈sharedClass G U i.val j.val∧sharedType G U i.val a=A := by
    intro a ha
    obtain ⟨j,hj,ha⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨ha,he⟩ := Finset.mem_filter.mp ha
    exact ⟨j,hj,ha,he⟩
  have hcard : Q.card=∑ j∈J,typeCount (anchorShared G U) (anchorType G U) i j A := by
    unfold Q
    apply Finset.card_biUnion
    intro j hj k hk hne
    apply Finset.disjoint_left.mpr
    intro a ha hb
    exact shared_pair_ne (fun h=>hne (Subtype.ext h))
      (fun h=>(Finset.mem_erase.mp hj).1 (Subtype.ext h.symm))
      (fun h=>(Finset.mem_erase.mp hk).1 (Subtype.ext h.symm))
      (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 rfl
  change (∑ j∈J,typeCount (anchorShared G U) (anchorType G U) i j A)≤A.card
  rw [←hcard]
  by_cases hQ:Q.Nonempty
  · obtain ⟨a,ha⟩ := hQ
    obtain ⟨j,hj,haj,hAe⟩ := hq a ha
    have hAsub : A⊆C := by rw [←hAe]; exact Finset.filter_subset _ _
    have hc : Clique G ((C\A)∪Q) := by
      intro x hx y hy hne
      rcases Finset.mem_union.mp hx with hx|hx <;> rcases Finset.mem_union.mp hy with hy|hy
      · exact private_clique hU i.property x (Finset.mem_sdiff.mp hx).1 y
          (Finset.mem_sdiff.mp hy).1 hne
      · obtain ⟨k,hk,hyk,hyt⟩ := hq y hy
        by_contra hh
        have hxA : x∈sharedType G U i.val y := mem_type.mpr ⟨(Finset.mem_sdiff.mp hx).1,
          fun h=>hh (G.adj_symm h)⟩
        rw [hyt] at hxA
        exact (Finset.mem_sdiff.mp hx).2 hxA
      · obtain ⟨k,hk,hxk,hxt⟩ := hq x hx
        by_contra hh
        have hyA : y∈sharedType G U i.val x := mem_type.mpr ⟨(Finset.mem_sdiff.mp hy).1,hh⟩
        rw [hxt] at hyA
        exact (Finset.mem_sdiff.mp hy).2 hyA
      · obtain ⟨k,hk,hxk,hxt⟩ := hq x hx
        obtain ⟨l,hl,hyl,hyt⟩ := hq y hy
        have hik:i.val≠k.val := fun he=>(Finset.mem_erase.mp hk).1 (Subtype.ext he.symm)
        have hil:i.val≠l.val := fun he=>(Finset.mem_erase.mp hl).1 (Subtype.ext he.symm)
        by_cases hkl:k=l
        · subst l
          obtain ⟨z,hz⟩ := type_nonempty (tight_anchor_facts hT hU) i.property hik hxk
          have hyz : z∈sharedType G U i.val y := by rw [hyt,←hxt]; exact hz
          have hzP : z∈pairBlock G U i.val k.val := Finset.mem_union_left _
            (Finset.mem_union_left _ (mem_type.mp hz).1)
          have hzx : z≠x := fun he=>Finset.disjoint_left.mp (private_shared_disjoint i.val i.val k.val hik)
            (he ▸ (mem_type.mp hz).1) hxk
          have hzy : z≠y := fun he=>Finset.disjoint_left.mp (private_shared_disjoint i.val i.val k.val hik)
            (he ▸ (mem_type.mp hyz).1) hyl
          exact pair_triple_adj hU i.property k.property hzP
            (Finset.mem_union_right _ hxk) (Finset.mem_union_right _ hyl) hzx hzy hne
            (fun h=>(mem_type.mp hz).2 (G.adj_symm h))
            (fun h=>(mem_type.mp hyz).2 (G.adj_symm h))
        · exact (type_cross_iff hT hU i.property k.property l.property hik hil
            (fun h=>hkl (Subtype.ext h)) hxk hyl).mpr (hxt.trans hyt.symm)
    have hd : Disjoint (C\A) Q := by
      apply Finset.disjoint_left.mpr
      intro x hx hQx
      obtain ⟨k,hk,hxk,_⟩ := hq x hQx
      have hik:i.val≠k.val := fun he=>(Finset.mem_erase.mp hk).1 (Subtype.ext he.symm)
      exact Finset.disjoint_left.mp (private_shared_disjoint i.val i.val k.val hik)
        (Finset.mem_sdiff.mp hx).1 hxk
    have hcl := clique_card_le G hc
    rw [Finset.card_union_of_disjoint hd,Finset.card_sdiff_of_subset hAsub] at hcl
    have hC : C.card=omega G := (tight_anchor_facts hT hU).private_size i.val i.property
    have hle := Finset.card_le_card hAsub
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hQ]
    simp

#print axioms actual_type_capacity
end Fajtlowicz
