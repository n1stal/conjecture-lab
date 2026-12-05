module
public import ESWeakCriticalCoset
public import Mathlib.Data.Finset.Interval
@[expose] public section
namespace ErdosSos1986
open Finset
open scoped Classical

theorem crit_edge_lower {α:Type*} [Fintype α] [DecidableEq α]
    {G:Finset (Finset α)} {E:Finset α} (he:E∈G) (h2:E.card=2) :
    ∃F,WeakOK G F ∧ F.card=2^(Fintype.card α-2) := by
  classical
  refine ⟨Icc E univ,?_,?_⟩
  · intro S hS T hT _
    exact ⟨E,he,Finset.subset_inter (mem_Icc.mp hS).1 (mem_Icc.mp hT).1⟩
  · rw [card_Icc_finset (subset_univ E),card_univ,h2]

theorem crit4_lower {α:Type*} [Fintype α] [DecidableEq α]
    {G:Finset (Finset α)} {Q:Finset α} (hq:CritClique G Q) (h4:Q.card=4) :
    ∃F,WeakOK G F ∧ F.card=5*2^(Fintype.card α-4) := by
  classical
  let A:=insert Q (Q.powersetCard 3)
  let U:Finset α:=univ \ Q
  let B:=U.powerset
  have ha {P:Finset α} (h:P∈A):P⊆Q ∧ 3≤P.card := by
    rcases mem_insert.mp h with he|hm
    · subst P;exact ⟨Subset.rfl,by omega⟩
    · obtain ⟨hs,hc⟩:=mem_powersetCard.mp hm;exact ⟨hs,by omega⟩
  have hb {T:Finset α} (h:T∈B):∀x∈T,x∉Q := by
    intro x hx;exact (mem_sdiff.mp ((mem_powerset.mp h) hx)).2
  let f:(Finset α × Finset α)→Finset α:=fun X=>X.1∪X.2
  let C:=A.product B
  have split {X:Finset α × Finset α} (hx:X∈C) :
      f X∩Q=X.1 ∧ f X\Q=X.2 := by
    obtain ⟨hp,ht⟩:=mem_product.mp hx
    constructor
    · ext x
      simp only [f,mem_inter,mem_union]
      exact ⟨fun h=>h.1.elim id (fun hz=>((hb ht x hz) h.2).elim),
        fun h=>⟨Or.inl h,(ha hp).1 h⟩⟩
    · ext x
      simp only [f,mem_sdiff,mem_union]
      exact ⟨fun h=>h.1.elim (fun hz=>(h.2 ((ha hp).1 hz)).elim) id,
        fun h=>⟨Or.inr h,hb ht x h⟩⟩
  have inj:Set.InjOn f (C:Set (Finset α × Finset α)) := by
    intro X hX Y hY he
    apply Prod.ext
    · rw [←(split hX).1,←(split hY).1,he]
    · rw [←(split hX).2,←(split hY).2,he]
  refine ⟨C.image f,?_,?_⟩
  · intro S hS T hT _
    obtain ⟨X,hX,rfl⟩:=mem_image.mp hS
    obtain ⟨Y,hY,rfl⟩:=mem_image.mp hT
    have x:=ha (mem_product.mp hX).1
    have y:=ha (mem_product.mp hY).1
    have hle: (X.1∪Y.1).card≤Q.card:=card_le_card (union_subset x.1 y.1)
    have hcount:=card_union_add_card_inter X.1 Y.1
    obtain ⟨a,ha',b,hb',hne⟩:=one_lt_card.mp (show 1<(X.1∩Y.1).card by omega)
    refine ⟨{a,b},hq a (x.1 (mem_inter.mp ha').1) b (y.1 (mem_inter.mp hb').2) hne,?_⟩
    intro z hz
    rcases mem_insert.mp hz with he|he
    · subst z;exact mem_inter.mpr ⟨mem_union_left _ (mem_inter.mp ha').1,mem_union_left _ (mem_inter.mp ha').2⟩
    · have hzb:z=b:=mem_singleton.mp he
      subst z;exact mem_inter.mpr ⟨mem_union_left _ (mem_inter.mp hb').1,mem_union_left _ (mem_inter.mp hb').2⟩
  · have hnot:Q∉Q.powersetCard 3:=by
      intro h;have h':=(mem_powersetCard.mp h).2;omega
    have hA:A.card=5:=by
      rw [show A=insert Q (Q.powersetCard 3) from rfl,card_insert_of_notMem hnot,card_powersetCard,h4]
      decide
    have hU:U.card=Fintype.card α-4:=by
      rw [show U=(univ:Finset α)\Q from rfl,card_sdiff_of_subset (subset_univ Q),card_univ,h4]
    rw [card_image_of_injOn inj]
    change (A ×ˢ B).card=_
    rw [card_product,hA,show B=U.powerset from rfl,card_powerset,hU]

end ErdosSos1986
#print axioms ErdosSos1986.crit4_lower
