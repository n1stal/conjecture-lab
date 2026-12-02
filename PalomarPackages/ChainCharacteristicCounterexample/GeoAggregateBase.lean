module
public import GeoPlaneBasic
public import IncidenceFlagBridge
public import ChainBound
@[expose] public section
namespace ChainChar
open Finset
open scoped BigOperators
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

def ordLineFamily : Set (Set E) := Set.range geoLineSet
def tagPairFamily : Set (Set E) := {L | ∃ x y:E,x≠y ∧ ((∃ b:K,x=Sum.inr b) ∨ (∃ b:K,y=Sum.inr b)) ∧ L={x,y}}
def ordTagPair (p:V)(b:K) : Set E := {Sum.inl p,Sum.inr b}
def twoTagPair (s:Finset K) : Set E := Sum.inr '' (↑s:Set K)
def pairsK : Finset (Finset K) := (univ:Finset K).powersetCard 2
def triplesK : Finset (Finset K) := (univ:Finset K).powersetCard 3
def ordTagTriple (p:V)(s:Finset K) : Set E := insert (Sum.inl p) (twoTagPair s)
def taggedVertFamily : Set (Set E) := Set.range (fun x : {A:GeoFlat 1//vertical A} × K => verticalSet x.1.val x.2)
def smallPlaneFamily : Set (Set E) := {H | ∃ (x y z:E),x≠y ∧ x≠z ∧ y≠z ∧ (∃ b c:K, y=Sum.inr b ∧ z=Sum.inr c) ∧ H={x,y,z}}

theorem card_K : Fintype.card K=q^2 := by simp [K,pow_two,ZMod.card]
theorem card_V : Fintype.card V=q^4 := by simp [V]; ring

section
variable {α : Type*} [Fintype α]
theorem family_card_ncard (S : Set (Set α)) : (familyFinset S).card = S.ncard := by
  rw [family_card]
  rfl

theorem family_mono {S T : Set (Set α)} (h:S⊆T) : familyFinset S⊆familyFinset T := by
  intro A hA
  exact (mem_familyFinset T A).mpr (h ((mem_familyFinset S A).mp hA))

theorem family_union [DecidableEq α] (S T:Set (Set α)) : familyFinset (S∪T)=familyFinset S∪familyFinset T := by
  classical
  ext A
  simp

theorem family_card_union [DecidableEq α] (S T:Set (Set α)) :
    (familyFinset (S∪T)).card≤(familyFinset S).card+(familyFinset T).card := by
  classical
  rw [family_union]
  exact card_union_le _ _

theorem family_range_le {A:Type*} [Finite A] (f:A→Set α) : (familyFinset (Set.range f)).card≤Nat.card A := by
  rw [family_card_ncard,←Set.image_univ]
  exact (Set.ncard_image_le).trans_eq (Set.ncard_univ A)

theorem family_range_eq {A:Type*} (f:A→Set α) (hf:Function.Injective f) :
    (familyFinset (Set.range f)).card=Nat.card A := by rw [family_card_ncard,Set.ncard_range_of_injective hf]

end

theorem pairsK_card : pairsK.card=(q^2).choose 2 := by simp [pairsK,pow_two]
theorem triplesK_card : triplesK.card=(q^2).choose 3 := by simp [triplesK,pow_two]

theorem tagPairs_subset : tagPairFamily⊆
    Set.range (fun x:V×K=>ordTagPair x.1 x.2) ∪ Set.range (fun s:{s:Finset K//s∈pairsK}=>twoTagPair s.val) := by
  rintro L ⟨x,y,hxy,ht,rfl⟩
  cases x with
  | inl p =>
    cases y with
    | inl p' => simp at ht
    | inr b => exact Or.inl ⟨(p,b),rfl⟩
  | inr b =>
    cases y with
    | inl p => exact Or.inl ⟨(p,b),by simp [ordTagPair,Set.pair_comm]⟩
    | inr c =>
      have hbc : b≠c := fun h=>hxy (congrArg Sum.inr h)
      exact Or.inr ⟨⟨{b,c},by simp [pairsK,hbc]⟩,by simp [twoTagPair]⟩

theorem tagPairs_card_le : (familyFinset tagPairFamily).card ≤ q^6+(q^2).choose 2 := by
  have h := card_le_card (family_mono tagPairs_subset)
  refine h.trans ((family_card_union _ _).trans ?_)
  have h1 := family_range_le (fun x:V×K=>ordTagPair x.1 x.2)
  have h2 := family_range_le (fun s:{s:Finset K//s∈pairsK}=>twoTagPair s.val)
  rw [Nat.card_eq_fintype_card,Fintype.card_prod,card_V,card_K,←pow_add] at h1
  rw [Nat.card_eq_fintype_card,Fintype.card_coe,pairsK_card] at h2
  exact Nat.add_le_add h1 h2

theorem family_pair_card_generic {α:Type*} [Fintype α] [DecidableEq α]
    (S : Set (Set α)) (hpair : ∀ A∈S,∃x y:α,x≠y ∧ A={x,y})
    (L:Finset α) (hL:L∈familyFinset S) : L.card=2 := by
  obtain ⟨x,y,hxy,h⟩ := hpair _ ((mem_familyFinset S L).mp hL)
  have he : L={x,y} := by apply coe_injective; simpa using h
  simp [he,hxy]

theorem tag_pair_count_generic {α:Type*} [Fintype α] [DecidableEq α] (P:α→Prop)
    (L:Finset α)
    (hL:L∈familyFinset {A | ∃x y:α,x≠y ∧ (P x∨P y) ∧ A={x,y}}) : L.card=2 := by
  apply family_pair_card_generic _ _ L hL
  intro A hA
  obtain ⟨x,y,hxy,_,he⟩:=hA
  exact ⟨x,y,hxy,he⟩


theorem smallPlanes_subset : smallPlaneFamily⊆
    Set.range (fun x:V×{s:Finset K//s∈pairsK}=>ordTagTriple x.1 x.2.val)
    ∪ Set.range (fun s:{s:Finset K//s∈triplesK}=>twoTagPair s.val) := by
  rintro H ⟨x,_,_,hxy,hxz,hyz,⟨b,c,rfl,rfl⟩,rfl⟩
  have hbc : b≠c := fun h=>hyz (congrArg Sum.inr h)
  cases x with
  | inl p =>
    exact Or.inl ⟨(p,⟨{b,c},by simp [pairsK,hbc]⟩),by simp [ordTagTriple,twoTagPair]⟩
  | inr a =>
    have hab : a≠b := fun h=>hxy (congrArg Sum.inr h)
    have hac : a≠c := fun h=>hxz (congrArg Sum.inr h)
    exact Or.inr ⟨⟨{a,b,c},by simp [triplesK,hab,hac,hbc]⟩,by simp [twoTagPair]⟩

theorem smallPlanes_card_le : (familyFinset smallPlaneFamily).card ≤ q^4*(q^2).choose 2+(q^2).choose 3 := by
  have h := card_le_card (family_mono smallPlanes_subset)
  refine h.trans ((family_card_union _ _).trans ?_)
  have h1 := family_range_le (fun x:V×{s:Finset K//s∈pairsK}=>ordTagTriple x.1 x.2.val)
  have h2 := family_range_le (fun s:{s:Finset K//s∈triplesK}=>twoTagPair s.val)
  rw [Nat.card_eq_fintype_card,Fintype.card_prod,card_V,Fintype.card_coe,pairsK_card] at h1
  rw [Nat.card_eq_fintype_card,Fintype.card_coe,triplesK_card] at h2
  exact Nat.add_le_add h1 h2

theorem ordTagTriple_inj : Function.Injective (fun x:V×{s:Finset K//s∈pairsK}=>ordTagTriple x.1 x.2.val) := by
  rintro ⟨p,s⟩ ⟨p',s'⟩ h
  change ordTagTriple p s.val=ordTagTriple p' s'.val at h
  congr 1
  · have hp : Sum.inl p∈ordTagTriple p' s'.val := h ▸ Set.mem_insert _ _
    simpa [ordTagTriple,twoTagPair] using hp
  · apply Subtype.ext
    ext t
    have h' := Set.ext_iff.mp h (Sum.inr t)
    simpa [ordTagTriple,twoTagPair] using h'

theorem ordTagTriple_mem (p:V)(s:{s:Finset K//s∈pairsK}) : ordTagTriple p s.val∈smallPlaneFamily := by
  have hc : s.val.card=2 := (mem_powersetCard.mp s.property).2
  obtain ⟨b,c,hbc,hs⟩ := card_eq_two.mp hc
  exact ⟨Sum.inl p,Sum.inr b,Sum.inr c,by simp,by simp,by simpa using hbc,⟨b,c,rfl,rfl⟩,by simp [ordTagTriple,twoTagPair,hs]⟩

theorem smallPlanes_card_ge : q^4*(q^2).choose 2 ≤ (familyFinset smallPlaneFamily).card := by
  have h := card_le_card (family_mono (show Set.range (fun x:V×{s:Finset K//s∈pairsK}=>ordTagTriple x.1 x.2.val)⊆smallPlaneFamily from by
    rintro _ ⟨⟨p,s⟩,rfl⟩
    exact ordTagTriple_mem p s))
  rw [family_range_eq _ ordTagTriple_inj,Nat.card_eq_fintype_card,Fintype.card_prod,card_V,Fintype.card_coe,pairsK_card] at h
  exact h

theorem geoPlanes_union : geoPlanes = Set.range geoPlaneSet ∪ (taggedVertFamily∪smallPlaneFamily) := by
  ext H
  simp only [geoPlanes,taggedVertFamily,smallPlaneFamily,Set.mem_union,Set.mem_ofPred_eq,Set.mem_range]
  constructor
  · rintro (h|⟨A,b,hv,h⟩|h)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨(⟨A,hv⟩,b),h.symm⟩)
    · exact Or.inr (Or.inr h)
  · rintro (h|⟨y,hy⟩|h)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨y.1.val,y.2,y.1.property,hy.symm⟩)
    · exact Or.inr (Or.inr h)

theorem geoLines_union : geoLines=ordLineFamily∪tagPairFamily := rfl

end
end ChainChar
