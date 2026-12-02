module

public import OboudiGraph

@[expose] public section

namespace Oboudi
open Finset
set_option linter.unusedSectionVars false
variable {V:Type*} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]

def NoIsolates : Prop := ∀ v:V, ∃ w:V,G.Adj v w
def Leaf (v:V) : Prop := ∃ w:V,G.Adj v w ∧ ∀ z:V,G.Adj v z → z=w
instance decidableLeaf (v:V) : Decidable (Leaf G v) := by unfold Leaf; infer_instance
def leafSet : Finset V := Finset.univ.filter (Leaf G)
def nonleafSet : Finset V := Finset.univ.filter (fun v=>¬Leaf G v)
def NoLeafAdj : Prop := ∀ u v, Leaf G u → Leaf G v → ¬G.Adj u v

noncomputable def leafOwner (v:V) (hv:Leaf G v) : V := Classical.choose hv
theorem leafOwner_adj (v:V) (hv:Leaf G v) : G.Adj v (leafOwner G v hv) :=
 (Classical.choose_spec hv).1
theorem leafOwner_unique (v:V) (hv:Leaf G v) {w:V} (hw:G.Adj v w) : w=leafOwner G v hv :=
 (Classical.choose_spec hv).2 _ hw

noncomputable def leafPair (v:V) : Finset V :=
 if h:Leaf G v then {v,leafOwner G v h} else ∅

theorem mem_leafSet {v:V} : v∈leafSet G ↔ Leaf G v := by simp [leafSet]
theorem mem_nonleafSet {v:V} : v∈nonleafSet G ↔ ¬Leaf G v := by simp [nonleafSet]
theorem leaf_owner_ne (v:V) (h:Leaf G v) : v≠leafOwner G v h :=
 (G.ne_of_adj (leafOwner_adj G v h))

theorem compl_invol (S:Finset V) : Finset.univ\(Finset.univ\S)=S := by ext; simp
theorem d_complement (k:ℕ) (hk:k≤Fintype.card V) :
 d G (Fintype.card V-k)=((Finset.univ.powersetCard k).filter (fun T:Finset V=>Dom G (Finset.univ\T))).card := by
 rw [d_eq_filter]
 let A := (Finset.univ.powersetCard (Fintype.card V-k)).filter (Dom G)
 let B := (Finset.univ.powersetCard k).filter (fun T:Finset V=>Dom G (Finset.univ\T))
 have he : A.image (fun S=>Finset.univ\S)=B := by
   ext T
   constructor
   · intro ht
     obtain ⟨S,hs,rfl⟩:=mem_image.mp ht
     have hS := mem_filter.mp hs
     have hc := (mem_powersetCard.mp hS.1).2
     apply mem_filter.mpr
     refine ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,?_⟩
     · rw [Finset.card_sdiff_of_subset (subset_univ S),card_univ,hc]; omega
     · rw [compl_invol]; exact hS.2
   · intro ht
     have hT := mem_filter.mp ht
     have hc := (mem_powersetCard.mp hT.1).2
     apply mem_image.mpr
     refine ⟨Finset.univ\T,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,hT.2⟩,compl_invol T⟩
     rw [Finset.card_sdiff_of_subset (subset_univ T),card_univ,hc]
 change A.card=B.card
 rw [←he,card_image_of_injective]
 intro S T he'
 have h := congrArg (fun W=>Finset.univ\W) he'
 simpa only [compl_invol] using h

theorem compl_dom_iff (T:Finset V) :
 Dom G (Finset.univ\T) ↔ ∀ v∈T,∃ w:V,w∉T ∧ G.Adj v w := by
 constructor
 · intro h v hv
   rcases h v with hv'|⟨w,hw,ha⟩
   · exact False.elim ((mem_sdiff.mp hv').2 hv)
   · exact ⟨w,(mem_sdiff.mp hw).2,ha⟩
 · intro h v
   by_cases hv:v∈T
   · obtain ⟨w,hw,ha⟩:=h v hv
     exact Or.inr ⟨w,mem_sdiff.mpr ⟨mem_univ _,hw⟩,ha⟩
   · exact Or.inl (mem_sdiff.mpr ⟨mem_univ _,hv⟩)

theorem d_pred (hI:NoIsolates G) (hn:1≤Fintype.card V) :
 d G (Fintype.card V-1)=Fintype.card V := by
 rw [d_complement G 1 hn]
 have h : ((Finset.univ.powersetCard 1).filter (fun T:Finset V=>Dom G (Finset.univ\T)))=
   (Finset.univ:Finset V).powersetCard 1 := by
   ext T
   rw [mem_filter]
   constructor
   · exact And.left
   · intro ht
     refine ⟨ht,?_⟩
     obtain ⟨v,rfl⟩ := Finset.card_eq_one.mp (mem_powersetCard.mp ht).2
     rw [compl_dom_iff]
     intro x hx
     have hx' := mem_singleton.mp hx
     subst x
     obtain ⟨w,ha⟩:=hI v
     exact ⟨w,by simp [G.ne_of_adj ha |>.symm],ha⟩
 rw [h,card_powersetCard,card_univ,Nat.choose_one_right]

def badPairs : Finset (Finset V) :=
 (Finset.univ.powersetCard 2).filter (fun T:Finset V=>¬Dom G (Finset.univ\T))

theorem bad_pair_of_leaf (v:V) (hv:Leaf G v) :
 leafPair G v∈badPairs G := by
 have hne:=leaf_owner_ne G v hv
 have he : leafPair G v={v,leafOwner G v hv} := by rw [leafPair,dite_eq_left hv]
 rw [he]
 apply mem_filter.mpr
 refine ⟨mem_powersetCard.mpr ⟨subset_univ _,by simp [hne]⟩,?_⟩
 intro h
 rw [compl_dom_iff] at h
 obtain ⟨w,hw,ha⟩:=h v (by simp)
 exact hw (by simp [leafOwner_unique G v hv ha])

theorem bad_pair_has_leaf (hI:NoIsolates G) {T:Finset V} (hT:T∈badPairs G) :
 ∃ v∈leafSet G, leafPair G v=T := by
 have h := mem_filter.mp hT
 have hc := (mem_powersetCard.mp h.1).2
 have hh := h.2
 rw [compl_dom_iff] at hh
 push Not at hh
 obtain ⟨v,hv,hall⟩ := hh
 obtain ⟨w,ha⟩:=hI v
 have hw:w∈T := by
   by_contra hn
   exact hall w hn ha
 have hne:=G.ne_of_adj ha
 have hset : T={v,w} := by
   symm
   apply Finset.eq_of_subset_of_card_le
   · exact insert_subset hv (singleton_subset_iff.mpr hw)
   · simp [hc,hne]
 have hvL:Leaf G v := by
   refine ⟨w,ha,?_⟩
   intro z hz
   have hzT:z∈T := by
     by_contra hn
     exact hall z hn hz
   rw [hset,mem_insert,mem_singleton] at hzT
   exact hzT.resolve_left ((G.ne_of_adj hz).symm)
 refine ⟨v,(mem_leafSet G).mpr hvL,?_⟩
 rw [leafPair,dite_eq_left hvL,hset,←leafOwner_unique G v hvL ha]

theorem leafPair_inj (hNA:NoLeafAdj G) : Set.InjOn (leafPair G) ↑(leafSet G) := by
 intro v hv w hw he
 have hvL := (mem_leafSet G).mp hv
 have hwL := (mem_leafSet G).mp hw
 have hvP : v∈leafPair G v := by rw [leafPair,dite_eq_left hvL]; simp
 rw [he,leafPair,dite_eq_left hwL,mem_insert,mem_singleton] at hvP
 rcases hvP with rfl|hvP
 · rfl
 · have ha:=leafOwner_adj G w hwL
   rw [←hvP] at ha
   exact False.elim (hNA w v hwL hvL ha)

theorem bad_pairs_card (hI:NoIsolates G) (hNA:NoLeafAdj G) :
 (badPairs G).card=(leafSet G).card := by
 have he:(leafSet G).image (leafPair G)=badPairs G := by
   ext T; constructor
   · intro h
     obtain ⟨v,hv,rfl⟩:=mem_image.mp h
     exact bad_pair_of_leaf G v ((mem_leafSet G).mp hv)
   · intro h
     exact mem_image.mpr (bad_pair_has_leaf G hI h)
 rw [←he,card_image_of_injOn (leafPair_inj G hNA)]

theorem d_pred_two (hI:NoIsolates G) (hNA:NoLeafAdj G) (hn:2≤Fintype.card V) :
 d G (Fintype.card V-2)+(leafSet G).card=(Fintype.card V).choose 2 := by
 rw [d_complement G 2 hn,←bad_pairs_card G hI hNA]
 unfold badPairs
 rw [Finset.card_filter_add_card_filter_not,card_powersetCard,card_univ]
end Oboudi
#print axioms Oboudi.d_pred
#print axioms Oboudi.d_pred_two
