module
public import SSExtFinal
@[expose] public section
namespace SimonovitsSos
open Finset Erdos272Prior
open scoped Classical

lemma icc_map_inj {Q : Finset (ℕ×ℕ)} (H : ∀ p∈Q,p.1≤p.2) :
    Set.InjOn (fun p : ℕ×ℕ=>Icc p.1 p.2) Q := by
  intro p hp q hq h
  change Icc p.1 p.2=Icc q.1 q.2 at h
  have h1 : p.1∈Icc q.1 q.2 := by rw [←h];exact mem_Icc.mpr ⟨le_rfl,H p hp⟩
  have h2 : p.2∈Icc q.1 q.2 := by rw [←h];exact mem_Icc.mpr ⟨H p hp,le_rfl⟩
  have h3 : q.1∈Icc p.1 p.2 := by rw [h];exact mem_Icc.mpr ⟨le_rfl,H q hq⟩
  have h4 : q.2∈Icc p.1 p.2 := by rw [h];exact mem_Icc.mpr ⟨H q hq,le_rfl⟩
  exact Prod.ext (Nat.le_antisymm (mem_Icc.mp h3).1 (mem_Icc.mp h1).1)
    (Nat.le_antisymm (mem_Icc.mp h2).2 (mem_Icc.mp h4).2)

theorem balanced_interval_lower {k n : ℕ} {F : Finset (Finset ℕ)} (hk : 2≤k)
    (hkn : k≤n) (hF : IsExtremalK k n F) :
    ((n-k+2)/2)*((n-k+3)/2)≤F.card := by
  classical
  let a := (n-k+2)/2
  let b := a+k-1
  let T := (Icc 1 a).product (Icc b n)
  let G := T.image (fun p=>Icc p.1 p.2)
  have ha : 1≤a := by dsimp [a];omega
  have hab : a<b := by dsimp [b];omega
  have hbn : b≤n := by dsimp [a,b];omega
  have hh : ∀ p∈T, 1≤p.1 ∧ p.1≤a ∧ b≤p.2 ∧ p.2≤n := by
    intro p hp
    have h1:=mem_Icc.mp (mem_product.mp hp).1
    have h2:=mem_Icc.mp (mem_product.mp hp).2
    exact ⟨h1.1,h1.2,h2.1,h2.2⟩
  have hs : ∀ S∈G,S⊆Icc 1 n ∧ Icc a b⊆S ∧ IsProg S := by
    intro S hS
    obtain ⟨p,hp,rfl⟩:=mem_image.mp hS
    obtain ⟨hl,hl',hr,hr'⟩:=hh p hp
    exact ⟨leftRight_interval_sub hl hr',leftRight_interval_sub hl' hr,
      hasStep_prog (interval_hasStep (by omega))⟩
  have size : k≤(Icc a b).card := by rw [Nat.card_Icc];dsimp [b];omega
  have hin : ∀ S∈G,∀ V∈G,k≤(S∩V).card := fun S h V h' =>
    size.trans (card_le_card (subset_inter (hs S h).2.1 (hs V h').2.1))
  have good : AdmissibleK k n G :=
    ⟨⟨fun S h=>mem_powerset.mpr (hs S h).1,
        fun S h V h' _=>ap_inter_positive (hs S h).2.2 (hs V h').2.2 (hk.trans (hin S h V h'))⟩,
      fun S h V h' _=>hin S h V h'⟩
  have hcard : G.card=T.card := card_image_of_injOn (icc_map_inj (by
    intro p hp; obtain ⟨_,hu,hv,_⟩:=hh p hp;omega))
  have hcalc : T.card=a*((n-k+3)/2) := by
    calc
      T.card=(Icc 1 a).card*(Icc b n).card := Finset.card_product _ _
      _=a*((n-k+3)/2) := by
        rw [Nat.card_Icc,Nat.card_Icc,Nat.add_sub_cancel]
        congr 1; dsimp [b,a];omega
  exact (show ((n-k+2)/2)*((n-k+3)/2)=G.card by rw [hcard,hcalc]).le.trans (hF.2 G good)

end SimonovitsSos
