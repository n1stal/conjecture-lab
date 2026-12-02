module

public import OboudiCoefficients

@[expose] public section

namespace Oboudi
open Finset
set_option linter.unusedSectionVars false
variable {V:Type*} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]

def pendants (v:V) : Finset V := (leafSet G).filter (G.Adj v)
def good : Finset V := (nonleafSet G).filter (fun v=>(pendants G v).card=1)
def HasPendant : Prop := ∀ v∈nonleafSet G,(pendants G v).Nonempty

theorem mem_pendants {v w:V} : w∈pendants G v ↔ Leaf G w ∧ G.Adj v w := by simp [pendants,mem_leafSet]

theorem leafOwner_nonleaf (hNA:NoLeafAdj G) (v:V) (h:Leaf G v) :
 leafOwner G v h∈nonleafSet G := by
 apply (mem_nonleafSet G).mpr
 intro he
 exact hNA v _ h he (leafOwner_adj G v h)

theorem nonleaf_dom (hNA:NoLeafAdj G) : Dom G (nonleafSet G) := by
 intro v
 by_cases h:Leaf G v
 · exact Or.inr ⟨leafOwner G v h,leafOwner_nonleaf G hNA v h,leafOwner_adj G v h⟩
 · exact Or.inl ((mem_nonleafSet G).mpr h)

theorem nonleaf_card : (nonleafSet G).card=Fintype.card V-(leafSet G).card := by
 have h := Finset.card_filter_add_card_filter_not (s:=(Finset.univ:Finset V)) (p:=Leaf G)
 change (leafSet G).card+(nonleafSet G).card=(Finset.univ:Finset V).card at h
 rw [card_univ] at h
 omega

theorem has_pendant_of_min (hI:NoIsolates G) (hNA:NoLeafAdj G) (γ:ℕ)
 (hγ:(nonleafSet G).card=γ) (hmin:∀ S:Finset V,Dom G S→γ≤S.card) :
 HasPendant G := by
 intro v hv
 by_contra H
 have hEmpty : pendants G v=∅ := Finset.not_nonempty_iff_eq_empty.mp H
 let S:=(nonleafSet G).erase v
 have hdom : Dom G S := by
   intro w
   by_cases hw:Leaf G w
   · let z:=leafOwner G w hw
     have hz:=leafOwner_nonleaf G hNA w hw
     have ha:=leafOwner_adj G w hw
     have hzne:z≠v := by
       intro he
       have hh : w∈pendants G v := (mem_pendants G).mpr ⟨hw,G.adj_symm (he ▸ ha)⟩
       rw [hEmpty] at hh; exact notMem_empty _ hh
     exact Or.inr ⟨z,mem_erase.mpr ⟨hzne,hz⟩,ha⟩
   · by_cases he:w=v
     · subst w
       obtain ⟨z,ha⟩ := hI v
       have hzne:= (G.ne_of_adj ha).symm
       have hzL:¬Leaf G z := by
         intro hL
         have hh := (mem_pendants G).mpr ⟨hL,ha⟩
         rw [hEmpty] at hh; exact notMem_empty _ hh
       exact Or.inr ⟨z,mem_erase.mpr ⟨hzne,(mem_nonleafSet G).mpr hzL⟩,ha⟩
     · exact Or.inl (mem_erase.mpr ⟨he,(mem_nonleafSet G).mpr hw⟩)
 have hcard:S.card=(nonleafSet G).card-1 := card_erase_of_mem hv
 have hp := Finset.card_pos.mpr ⟨v,hv⟩
 have H := hmin S hdom
 omega

noncomputable def owner (v:V) : V :=
 if h:Leaf G v then leafOwner G v h else v

theorem owner_mem (hNA:NoLeafAdj G) (v:V) : owner G v∈nonleafSet G := by
 unfold owner
 split
 · exact leafOwner_nonleaf _ hNA _ ‹Leaf G v›
 · exact (mem_nonleafSet G).mpr ‹¬Leaf G v›

theorem owner_self {v:V} (hv:v∈nonleafSet G) : owner G v=v := by
 unfold owner
 rw [dite_eq_right ((mem_nonleafSet G).mp hv)]

theorem owner_leaf {v:V} (hv:Leaf G v) : owner G v=leafOwner G v hv := by
 rw [owner,dite_eq_left hv]
theorem owner_adj {v:V} (hv:Leaf G v) : G.Adj v (owner G v) := by rw [owner_leaf G hv]; exact leafOwner_adj G v hv

theorem pendants_owner {v w:V} (hw:w∈pendants G v) : owner G w=v := by
 have ⟨hL,ha⟩ := (mem_pendants G).mp hw
 rw [owner_leaf G hL]
 exact (leafOwner_unique G w hL (G.adj_symm ha)).symm

theorem dominates_owner_surj (hNA:NoLeafAdj G) (hP:HasPendant G) {S:Finset V} (hD:Dom G S) :
 S.image (owner G)=nonleafSet G := by
 ext v
 constructor
 · intro hv
   obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
   exact owner_mem G hNA w
 · intro hv
   obtain ⟨w,hw⟩ := hP v hv
   have ⟨hL,ha⟩ := (mem_pendants G).mp hw
   rcases hD w with hws|⟨z,hzs,haz⟩
   · exact mem_image.mpr ⟨w,hws,pendants_owner G hw⟩
   · have hzv : z=v := by
       rw [leafOwner_unique G w hL haz,←owner_leaf G hL,pendants_owner G hw]
     subst z
     exact mem_image.mpr ⟨v,hzs,owner_self G hv⟩

theorem min_owner_inj (hNA:NoLeafAdj G) (hP:HasPendant G) {S:Finset V}
 (hD:Dom G S) (hcard:S.card=(nonleafSet G).card) : Set.InjOn (owner G) ↑S := by
 apply Finset.card_image_iff.mp
 rw [dominates_owner_surj G hNA hP hD,hcard]

noncomputable def leafChoice (v:V) : V :=
 if h:(pendants G v).Nonempty then Classical.choose h else v
theorem leafChoice_mem {v:V} (h:(pendants G v).Nonempty) :
 leafChoice G v∈pendants G v := by rw [leafChoice,dite_eq_left h]; exact Classical.choose_spec h
theorem good_nonleaf {v:V} (hv:v∈good G) : v∈nonleafSet G := (mem_filter.mp hv).1
theorem good_count {v:V} (hv:v∈good G) : (pendants G v).card=1 := (mem_filter.mp hv).2
theorem good_leafChoice {v:V} (hv:v∈good G) :
 leafChoice G v∈pendants G v := leafChoice_mem G (Finset.card_pos.mp (by rw [good_count G hv]; decide))
theorem good_singleton {v w:V} (hv:v∈good G) (hw:w∈pendants G v) : w=leafChoice G v :=
 Finset.card_le_one.mp (by rw [good_count G hv]) _ hw _ (good_leafChoice G hv)

noncomputable def chosen (A:Finset V) (v:V) : V :=
 if v∈A then leafChoice G v else v
noncomputable def choiceSet (A:Finset V) : Finset V :=
 (nonleafSet G).image (chosen G A)

theorem chosen_owner {A:Finset V} (hA:A⊆good G) {v:V} (hv:v∈nonleafSet G) :
 owner G (chosen G A v)=v := by
 unfold chosen
 split
 · exact pendants_owner G (good_leafChoice G (hA ‹v∈A›))
 · exact owner_self G hv

theorem choiceSet_card {A:Finset V} (hA:A⊆good G) :
 (choiceSet G A).card=(nonleafSet G).card := by
 apply Finset.card_image_of_injOn
 intro v hv w hw he
 calc
   v=owner G (chosen G A v) := (chosen_owner G hA hv).symm
   _=owner G (chosen G A w) := congrArg (owner G) he
   _=w := chosen_owner G hA hw

theorem choiceSet_dom (hNA:NoLeafAdj G) {A:Finset V} (hA:A⊆good G) :
 Dom G (choiceSet G A) := by
 intro w
 by_cases hw:Leaf G w
 · let v:=owner G w
   have hv:=owner_mem G hNA w
   have ha:=owner_adj G hw
   have hp : w∈pendants G v := (mem_pendants G).mpr ⟨hw,G.adj_symm ha⟩
   by_cases h:v∈A
   · left
     have he:=good_singleton G (hA h) hp
     exact mem_image.mpr ⟨v,hv,by simp [chosen,h,he]⟩
   · right
     exact ⟨v,mem_image.mpr ⟨v,hv,by simp [chosen,h]⟩,ha⟩
 · have hv := (mem_nonleafSet G).mpr hw
   by_cases h:w∈A
   · right
     have hp := good_leafChoice G (hA h)
     exact ⟨leafChoice G w,mem_image.mpr ⟨w,hv,by simp [chosen,h]⟩,
       ((mem_pendants G).mp hp).2⟩
   · left
     exact mem_image.mpr ⟨w,hv,by simp [chosen,h]⟩

theorem recover_A {A:Finset V} (hA:A⊆good G) :
 nonleafSet G\choiceSet G A=A := by
 ext v
 constructor
 · intro h
   have ⟨hv,hnot⟩ := mem_sdiff.mp h
   by_contra hn
   exact hnot (mem_image.mpr ⟨v,hv,by simp [chosen,hn]⟩)
 · intro h
   have hv := good_nonleaf G (hA h)
   refine mem_sdiff.mpr ⟨hv,?_⟩
   intro hm
   obtain ⟨w,hw,he⟩:=mem_image.mp hm
   have howner := chosen_owner G hA hw
   rw [he,owner_self G hv] at howner
   subst w
   have hL := ((mem_pendants G).mp (good_leafChoice G (hA h))).1
   have h_eq : leafChoice G v=v := by simpa [chosen,h] using he
   exact (mem_nonleafSet G).mp hv (h_eq ▸ hL)

theorem choiceSet_inj : Set.InjOn (choiceSet G) ↑(good G).powerset := by
 intro A hA B hB he
 have hA':A⊆good G:=mem_powerset.mp hA
 have hB':B⊆good G:=mem_powerset.mp hB
 calc
   A=nonleafSet G\choiceSet G A := (recover_A G hA').symm
   _=nonleafSet G\choiceSet G B := by rw [he]
   _=B := recover_A G hB'
theorem choiceSet_surj (hNA:NoLeafAdj G) (hP:HasPendant G)
 {S:Finset V} (hD:Dom G S) (hcard:S.card=(nonleafSet G).card) :
 ∃ A:Finset V,A⊆good G ∧ choiceSet G A=S := by
 let A:=nonleafSet G\S
 have hSurj:=dominates_owner_surj G hNA hP hD
 have hinj:=min_owner_inj G hNA hP hD hcard
 have hA:A⊆good G := by
   intro v hv
   have ⟨hvN,hvS⟩ := mem_sdiff.mp hv
   have hvm:v∈S.image (owner G) := by rw [hSurj]; exact hvN
   obtain ⟨w,hw,hown⟩:=mem_image.mp hvm
   have hwL:Leaf G w := by
     by_contra hn
     have he:=owner_self G ((mem_nonleafSet G).mpr hn)
     rw [he] at hown
     exact hvS (hown ▸ hw)
   have hwP:w∈pendants G v := by
     apply (mem_pendants G).mpr
     exact ⟨hwL,by have h:=owner_adj G hwL; rw [hown] at h; exact G.adj_symm h⟩
   have hsingle:pendants G v={w} := by
     ext z
     constructor
     · intro hz
       have hzL:=((mem_pendants G).mp hz).1
       have hzown:=pendants_owner G hz
       have hzS:z∈S := by
         rcases hD z with h|⟨y,hy,ha⟩
         · exact h
         · have he:y=v := by rw [leafOwner_unique G z hzL ha,←owner_leaf G hzL,hzown]
           exact False.elim (hvS (he ▸ hy))
       have he:=hinj hzS hw (hzown.trans hown.symm)
       exact mem_singleton.mpr he
     · intro hz; rwa [mem_singleton.mp hz]
   exact mem_filter.mpr ⟨hvN,by rw [hsingle,card_singleton]⟩
 refine ⟨A,hA,?_⟩
 apply Finset.eq_of_subset_of_card_le
 · intro w hw
   obtain ⟨v,hv,rfl⟩:=mem_image.mp hw
   by_cases hvA:v∈A
   · have hvG:=hA hvA
     have hvm:v∈S.image (owner G) := by rw [hSurj]; exact hv
     obtain ⟨z,hz,hown⟩:=mem_image.mp hvm
     have hzL:Leaf G z := by
       by_contra hn
       have he:=owner_self G ((mem_nonleafSet G).mpr hn)
       rw [he] at hown
       exact (mem_sdiff.mp hvA).2 (hown ▸ hz)
     have hzP:z∈pendants G v := by
       apply (mem_pendants G).mpr
       exact ⟨hzL,by have h:=owner_adj G hzL; rw [hown] at h; exact G.adj_symm h⟩
     have he:=good_singleton G hvG hzP
     simpa [chosen,hvA,←he] using hz
   · have hvS:v∈S := by
       by_contra hn
       exact hvA (mem_sdiff.mpr ⟨hv,hn⟩)
     simpa [chosen,hvA] using hvS
 · rw [choiceSet_card G hA,hcard]

theorem min_dom_count (hNA:NoLeafAdj G) (hP:HasPendant G) :
 d G (nonleafSet G).card = 2 ^ (good G).card := by
 have he : (good G).powerset.image (choiceSet G) =
   (domSets G).filter (fun S=>S.card=(nonleafSet G).card) := by
   ext S
   constructor
   · intro hs
     obtain ⟨A,hA,rfl⟩:=mem_image.mp hs
     have hA':A⊆good G:=mem_powerset.mp hA
     exact mem_filter.mpr ⟨(mem_domSets G).mpr (choiceSet_dom G hNA hA'),choiceSet_card G hA'⟩
   · intro hs
     have h:=mem_filter.mp hs
     obtain ⟨A,hA,he⟩:=choiceSet_surj G hNA hP ((mem_domSets G).mp h.1) h.2
     exact mem_image.mpr ⟨A,mem_powerset.mpr hA,he⟩
 unfold d
 rw [←he,Finset.card_image_of_injOn (choiceSet_inj G),card_powerset]

theorem pendant_sum (hNA:NoLeafAdj G) :
 (leafSet G).card=∑ v∈nonleafSet G,(pendants G v).card := by
 have h := Finset.card_eq_sum_card_fiberwise (s:=leafSet G) (t:=nonleafSet G) (f:=owner G)
   (fun v _ => owner_mem G hNA v)
 rw [h]
 apply Finset.sum_congr rfl
 intro v hv
 congr 1
 ext w
 constructor
 · intro hw
   have ⟨hL,hown⟩:=mem_filter.mp hw
   have hL':Leaf G w:=(mem_leafSet G).mp hL
   have ha:=owner_adj G hL'
   rw [hown] at ha
   exact (mem_pendants G).mpr ⟨hL',G.adj_symm ha⟩
 · intro hw
   exact mem_filter.mpr ⟨(mem_leafSet G).mpr ((mem_pendants G).mp hw).1,pendants_owner G hw⟩

theorem recover_graph (hI:NoIsolates G) (hNA:NoLeafAdj G) (u v:ℕ)
 (hn:Fintype.card V=2*u+3*v)
 (hℓ:(leafSet G).card=u+2*v)
 (hmin:∀ S:Finset V,Dom G S→u+v≤S.card)
 (hd:d G (u+v)=2^u) :
 ∀ w∈nonleafSet G,(pendants G w).card=1 ∨ (pendants G w).card=2 := by
 have hN:(nonleafSet G).card=u+v := by rw [nonleaf_card G,hn,hℓ]; omega
 have H := has_pendant_of_min G hI hNA (u+v) hN hmin
 have hd' := min_dom_count G hNA H
 rw [hN,hd] at hd'
 have hg:(good G).card=u := by
   by_contra hne
   rcases lt_or_gt_of_ne hne with h|h
   · have hh := Nat.pow_lt_pow_right (by decide : 1<2) h
     omega
   · have hh := Nat.pow_lt_pow_right (by decide : 1<2) h
     omega
 have hsum:=pendant_sum G hNA
 have hbase : ∑ w∈nonleafSet G,(if w∈good G then 1 else 2)=u+2*v := by
   have hfilter : (nonleafSet G).filter (fun w=>w∈good G)=good G := by
     ext w
     simp only [mem_filter]
     exact ⟨And.right,fun h=>⟨good_nonleaf G h,h⟩⟩
   have hcount : ∑ w∈nonleafSet G,(if w∈good G then (1:ℕ) else 0)=(good G).card := by
     rw [Finset.sum_boole,hfilter]
     simp
   have hsplit : (∑ w∈nonleafSet G,(if w∈good G then (1:ℕ) else 2))+
       (∑ w∈nonleafSet G,(if w∈good G then (1:ℕ) else 0))=2*(nonleafSet G).card := by
     rw [←Finset.sum_add_distrib]
     calc
       _ = ∑ w∈nonleafSet G,(2:ℕ) := by
         apply Finset.sum_congr rfl
         intro w hw
         split_ifs <;> decide
       _ = _ := by simp [Nat.mul_comm]
   rw [hcount,hN,hg] at hsplit
   omega
 intro w hw
 have hpos:=Finset.card_pos.mpr (H w hw)
 by_contra hbad
 push Not at hbad
 have hle : ∀ x∈nonleafSet G,(if x∈good G then 1 else 2)≤(pendants G x).card := by
   intro x hx
   by_cases h:x∈good G
   · simp [h,good_count G h]
   · have hp:=Finset.card_pos.mpr (H x hx)
     have hn1:(pendants G x).card≠1 := by intro he; exact h (mem_filter.mpr ⟨hx,he⟩)
     simp [h]; omega
 have hnot:w∉good G := by intro hg; exact hbad.1 (good_count G hg)
 have hlt : (if w∈good G then 1 else 2)<(pendants G w).card := by simp [hnot]; omega
 have hs := Finset.sum_lt_sum (s:=nonleafSet G) hle ⟨w,hw,hlt⟩
 rw [hbase,←hsum,hℓ] at hs
 omega

end Oboudi
#print axioms Oboudi.recover_graph
