module
public import EHPLowerGeometry
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section
namespace ErdosHobbsPayan1982
open Finset
open scoped BigOperators Classical
namespace Lower
variable {t:ℕ}

lemma card_label (t:ℕ) : Fintype.card (Label t)=t^5 := by
  simp [Label,Fintype.card_prod]
  ring

lemma card_mode (t:ℕ) : Fintype.card (Mode t)=t^2+t^3 := by
  simp [Mode,Fintype.card_sum,Fintype.card_prod]
  ring

lemma card_mode_le (ht:0<t) : Fintype.card (Mode t)≤2*t^3 := by
  have hp : t^2≤t^3 := pow_le_pow_right₀ (by omega) (by decide)
  rw [card_mode]
  omega

lemma label_le_eight (ht:0<t) : Fintype.card (Label t)≤t^8 := by
  rw [card_label]
  exact pow_le_pow_right₀ (by omega) (by decide)

noncomputable def coreSet (i:Label t) : Finset (Pair t) :=
  univ.filter (Endpoint i)

lemma mem_coreSet (i:Label t)(p:Pair t) : p∈coreSet i↔Endpoint i p := by
  classical
  simp [coreSet]

lemma coreSet_card (i:Label t) : (coreSet i).card≤2*t^5 := by
  classical
  let A := (univ:Finset (Label t)).image (fun j=>(i,j))
  let B := (univ:Finset (Label t)).image (fun j=>(j,i))
  have hs : coreSet i⊆A∪B := by
    intro p hp
    rcases (mem_coreSet i p).mp hp with he|he
    · exact mem_union.mpr (Or.inl (mem_image.mpr ⟨p.2,mem_univ _,by simp [he]⟩))
    · exact mem_union.mpr (Or.inr (mem_image.mpr ⟨p.1,mem_univ _,by simp [he]⟩))
  have ha : A.card≤t^5 := card_image_le.trans_eq (by rw [card_univ,card_label])
  have hb : B.card≤t^5 := card_image_le.trans_eq (by rw [card_univ,card_label])
  exact (card_le_card hs).trans ((card_union_le _ _).trans (by omega))

noncomputable def smallSet (g:Fin t×Fin t) : Finset (Label t) :=
  (univ:Finset (Fin (t^3))).image (fun k=>(g.1,g.2,k))

lemma mem_smallSet (g:Fin t×Fin t)(i:Label t) :
    i∈smallSet g↔SmallChunk g i := by
  classical
  constructor
  · intro hi
    obtain ⟨k,hk,he⟩:=mem_image.mp hi
    rw [←he]
    exact ⟨rfl,rfl⟩
  · intro hi
    rcases hi with ⟨h1,h2⟩
    exact mem_image.mpr ⟨i.2.2,mem_univ _,Prod.ext h1.symm (Prod.ext h2.symm rfl)⟩

lemma smallSet_card (g:Fin t×Fin t) : (smallSet g).card≤t^3 :=
  card_image_le.trans_eq (by simp)

noncomputable def largeSet (g:Fin t) : Finset (Label t) :=
  (univ:Finset (Fin t×Fin (t^3))).image (fun p=>(g,p.1,p.2))

lemma mem_largeSet (g:Fin t)(i:Label t) : i∈largeSet g↔i.1=g := by
  classical
  constructor
  · intro hi
    obtain ⟨p,hp,he⟩:=mem_image.mp hi
    rw [←he]
  · intro hi
    exact mem_image.mpr ⟨i.2,mem_univ _,Prod.ext hi.symm rfl⟩

lemma largeSet_card (g:Fin t) : (largeSet g).card≤t^4 := by
  apply card_image_le.trans_eq
  simp [Fintype.card_prod]
  ring

noncomputable def macroSet (g:Fin t×(Fin t×Fin t)) : Finset (Label t) :=
  largeSet g.1∪largeSet g.2.1∪largeSet g.2.2

lemma mem_macroSet (g:Fin t×(Fin t×Fin t))(i:Label t) :
    i∈macroSet g↔MacroTriple g i := by
  simp [macroSet,MacroTriple,mem_largeSet]

lemma macroSet_card (g:Fin t×(Fin t×Fin t)) : (macroSet g).card≤3*t^4 := by
  have h1:=card_union_le (largeSet g.1) (largeSet g.2.1)
  have h2:=card_union_le (largeSet g.1∪largeSet g.2.1) (largeSet g.2.2)
  change (largeSet g.1∪largeSet g.2.1∪largeSet g.2.2).card≤_
  have ha:=largeSet_card g.1
  have hb:=largeSet_card g.2.1
  have hc:=largeSet_card g.2.2
  omega

noncomputable def modeSet (Q:Mode t) : Finset (Pair t) :=
  univ.filter (InMode Q)

lemma mem_modeSet (Q:Mode t)(p:Pair t) : p∈modeSet Q↔InMode Q p := by
  classical
  simp [modeSet]

lemma modeSet_card (Q:Mode t) : (modeSet Q).card≤9*t^8 := by
  classical
  rcases Q with g|g
  · have hs : modeSet (Sum.inl g)⊆(smallSet g).biUnion coreSet := by
      intro p hp
      rcases (mem_modeSet _ p).mp hp with h|h
      · exact mem_biUnion.mpr ⟨p.1,(mem_smallSet _ _).mpr h,
          (mem_coreSet _ _).mpr (Or.inl rfl)⟩
      · exact mem_biUnion.mpr ⟨p.2,(mem_smallSet _ _).mpr h,
          (mem_coreSet _ _).mpr (Or.inr rfl)⟩
    calc
      _ ≤ _ := card_le_card hs
      _ ≤ (smallSet g).card*(2*t^5) :=
        card_biUnion_le_card_mul _ _ _ (fun i hi=>coreSet_card i)
      _ ≤ t^3*(2*t^5) := Nat.mul_le_mul_right _ (smallSet_card g)
      _ = 2*t^8 := by ring
      _ ≤ _ := by omega
  · have hs : modeSet (Sum.inr g)⊆(macroSet g)×ˢ(macroSet g) := by
      intro p hp
      obtain ⟨h1,h2⟩:=(mem_modeSet _ p).mp hp
      exact mem_product.mpr ⟨(mem_macroSet _ _).mpr h1,(mem_macroSet _ _).mpr h2⟩
    calc
      _ ≤ ((macroSet g)×ˢ(macroSet g)).card := card_le_card hs
      _ = (macroSet g).card*(macroSet g).card := card_product _ _
      _ ≤ (3*t^4)*(3*t^4) := Nat.mul_le_mul (macroSet_card g) (macroSet_card g)
      _ = _ := by ring

noncomputable def privateBank (i:Label t) : Finset (Vtx t) :=
  (univ:Finset (Fin (t^8))).image (pv i)
noncomputable def coreBank (S:Finset (Pair t)) : Finset (Vtx t) := S.image xv
noncomputable def yBank (i:Label t) : Finset (Vtx t) :=
  (univ:Finset (Mode t)).image (fun Q=>yv Q i)
noncomputable def auxBank (t:ℕ) : Finset (Vtx t) :=
  ((univ:Finset (Mode t×Label t)).image (fun p=>yv p.1 p.2)) ∪
    ((univ:Finset (Mode t×Mode t)).image (fun p=>zv p.1 p.2))

lemma mem_privateBank (i:Label t)(k:Fin (t^8)) : pv i k∈privateBank i :=
  mem_image.mpr ⟨k,mem_univ _,rfl⟩
lemma mem_coreBank {S:Finset (Pair t)}{p:Pair t}(hp:p∈S) : xv p∈coreBank S :=
  mem_image.mpr ⟨p,hp,rfl⟩
lemma mem_yBank (i:Label t)(Q:Mode t) : yv Q i∈yBank i :=
  mem_image.mpr ⟨Q,mem_univ _,rfl⟩
lemma mem_aux_y (i:Label t)(Q:Mode t) : yv Q i∈auxBank t :=
  mem_union.mpr (Or.inl (mem_image.mpr ⟨(Q,i),mem_univ _,rfl⟩))
lemma mem_aux_z (Q R:Mode t) : zv Q R∈auxBank t :=
  mem_union.mpr (Or.inr (mem_image.mpr ⟨(Q,R),mem_univ _,rfl⟩))

lemma privateBank_card (i:Label t) : (privateBank i).card≤t^8 :=
  card_image_le.trans_eq (by simp)
lemma coreBank_card (S:Finset (Pair t)) : (coreBank S).card≤S.card := card_image_le
lemma yBank_card (ht:0<t)(i:Label t) : (yBank i).card≤2*t^8 := by
  have hh:t^3≤t^8 := pow_le_pow_right₀ (by omega) (by decide)
  calc
    _ ≤ Fintype.card (Mode t) := card_image_le.trans_eq (by simp)
    _ ≤ 2*t^3 := card_mode_le ht
    _ ≤ _ := Nat.mul_le_mul_left _ hh

lemma auxBank_card (ht:0<t) : (auxBank t).card≤6*t^8 := by
  have h1 : ((univ:Finset (Mode t×Label t)).image (fun p=>yv p.1 p.2)).card≤2*t^8 := by
    calc
      _ ≤ Fintype.card (Mode t×Label t) := card_image_le.trans_eq (by simp)
      _ = Fintype.card (Mode t)*t^5 := by rw [Fintype.card_prod,card_label]
      _ ≤ (2*t^3)*t^5 := Nat.mul_le_mul_right _ (card_mode_le ht)
      _ = _ := by ring
  have h2 : ((univ:Finset (Mode t×Mode t)).image (fun p=>zv p.1 p.2)).card≤4*t^8 := by
    have hh:t^6≤t^8 := pow_le_pow_right₀ (by omega) (by decide)
    calc
      _ ≤ Fintype.card (Mode t×Mode t) := card_image_le.trans_eq (by simp)
      _ = Fintype.card (Mode t)*Fintype.card (Mode t) := Fintype.card_prod _ _
      _ ≤ (2*t^3)*(2*t^3) := Nat.mul_le_mul (card_mode_le ht) (card_mode_le ht)
      _ = 4*t^6 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hh
  exact (card_union_le _ _).trans (by omega)

end Lower
end ErdosHobbsPayan1982
