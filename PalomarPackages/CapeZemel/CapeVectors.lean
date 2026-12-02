module
public import CapeHarmonic
public import CapeMatching
@[expose] public section
open Finset
namespace CapeZemel
noncomputable section
variable {α:Type*} [DecidableEq α] [LinearOrder α] {S:Finset α}
set_option linter.unusedSectionVars false
namespace BracketMatching

def selected (M:BracketMatching S) (B:Finset α) : Prop :=
  B⊆M.lefts∪M.rights ∧ ∀ p∈M.arcs, (p.1∈B ↔ p.2∉B)

instance (M:BracketMatching S) (B:Finset α) : Decidable (M.selected B) := Classical.propDecidable _

def harmonicVec (M:BracketMatching S) {r:ℕ} (B:Layer S r) : ℚ :=
  if M.selected B.val then (-1:ℚ)^(B.val∩M.lefts).card else 0

lemma left_mem (M:BracketMatching S) {p:α×α} (hp:p∈M.arcs) : p.1∈M.lefts :=
  mem_image.mpr ⟨p,hp,rfl⟩
lemma right_mem (M:BracketMatching S) {p:α×α} (hp:p∈M.arcs) : p.2∈M.rights :=
  mem_image.mpr ⟨p,hp,rfl⟩
lemma left_not_right (M:BracketMatching S) {p:α×α} (hp:p∈M.arcs) : p.1∉M.rights :=
  (disjoint_left.mp M.lefts_disjoint_rights) (M.left_mem hp)
lemma right_not_left (M:BracketMatching S) {p:α×α} (hp:p∈M.arcs) : p.2∉M.lefts :=
  (disjoint_left.mp M.lefts_disjoint_rights.symm) (M.right_mem hp)

lemma selected_lefts (M:BracketMatching S) : M.selected M.lefts := by
  refine ⟨subset_union_left,?_⟩
  intro p hp
  exact iff_of_true (M.left_mem hp) (M.right_not_left hp)
lemma selected_rights (M:BracketMatching S) : M.selected M.rights := by
  refine ⟨subset_union_right,?_⟩
  intro p hp
  exact iff_of_false (M.left_not_right hp) (not_not_intro (M.right_mem hp))

lemma harmonicVec_nonzero_iff (M:BracketMatching S) {r:ℕ} (B:Layer S r) :
    M.harmonicVec B≠0 ↔ M.selected B.val := by
  by_cases h:M.selected B.val <;> simp [harmonicVec,h]

lemma harmonicVec_at_rights (M:BracketMatching S) {r:ℕ} (hm:M.arcs.card=r) :
    M.harmonicVec (mkLayer M.rights_sub (M.rights_card.trans hm))=1 := by
  have he:M.rights∩M.lefts=∅:=disjoint_iff_inter_eq_empty.mp M.lefts_disjoint_rights.symm
  simp [harmonicVec,mkLayer,M.selected_rights,he]

lemma harmonicVec_at_lefts (M:BracketMatching S) {r:ℕ} (hm:M.arcs.card=r) :
    M.harmonicVec (mkLayer M.lefts_sub (M.lefts_card.trans hm))=(-1:ℚ)^r := by
  simp [harmonicVec,mkLayer,M.selected_lefts,M.lefts_card,hm]

def chooseEnd (B:Finset α) (p:α×α) : α := if p.1∈B then p.1 else p.2

lemma chooseEnd_injective (M:BracketMatching S) (B:Finset α) :
    Set.InjOn (chooseEnd B) M.arcs := by
  intro p hp q hq he
  by_contra hne
  have hh:=M.disjoint p hp q hq hne
  unfold chooseEnd at he
  split at he <;> split at he
  · exact hh.1 he
  · exact hh.2.1 he
  · exact hh.2.2.1 he
  · exact hh.2.2.2 he

lemma selected_image (M:BracketMatching S) (B:Finset α) (h:M.selected B) :
    M.arcs.image (chooseEnd B)=B := by
  ext x
  constructor
  · intro hx
    obtain ⟨p,hp,rfl⟩:=mem_image.mp hx
    unfold chooseEnd
    by_cases h1:p.1∈B
    · simp [h1]
    · have h2:p.2∈B:=by by_contra hn; exact h1 ((h.2 p hp).mpr hn)
      simp [h1,h2]
  · intro hx
    rcases mem_union.mp (h.1 hx) with hxL|hxR
    · obtain ⟨p,hp,rfl⟩:=mem_image.mp hxL
      exact mem_image.mpr ⟨p,hp,ite_eq_left hx⟩
    · obtain ⟨p,hp,rfl⟩:=mem_image.mp hxR
      exact mem_image.mpr ⟨p,hp,ite_eq_right (fun he=>(h.2 p hp).mp he hx)⟩

lemma missing_arc (M:BracketMatching S) (A:Finset α) (hcard:A.card<M.arcs.card) :
    ∃ p∈M.arcs,p.1∉A ∧ p.2∉A := by
  by_contra hh
  push Not at hh
  have hsub:M.arcs.image (chooseEnd A)⊆A:=by
    intro x hx
    obtain ⟨p,hp,rfl⟩:=mem_image.mp hx
    unfold chooseEnd
    by_cases h1:p.1∈A
    · simp [h1]
    · have h2:=hh p hp h1
      simp [h1,h2]
  have hc:=card_le_card hsub
  rw [card_image_of_injOn (M.chooseEnd_injective A)] at hc
  omega

def toggleArc (B:Finset α) (p:α×α) : Finset α :=
  if p.1∈B then insert p.2 (B.erase p.1) else insert p.1 (B.erase p.2)

lemma toggle_mem_same (B:Finset α) (p:α×α) {x:α} (h1:x≠p.1) (h2:x≠p.2) :
    x∈toggleArc B p ↔ x∈B := by
  unfold toggleArc
  split <;> simp [h1,h2]

lemma toggle_endpoints (B:Finset α) (p:α×α) (hp:p.1≠p.2)
    (hb:p.1∈B ↔ p.2∉B) :
    (p.1∈toggleArc B p ↔ p.1∉B) ∧ (p.2∈toggleArc B p ↔ p.2∉B) := by
  unfold toggleArc
  by_cases h1:p.1∈B
  · have h2:=hb.mp h1
    simp [h1,h2,hp]
  · have h2:p.2∈B:=by by_contra hn; exact h1 (hb.mpr hn)
    simp [h1,h2,hp.symm]

lemma toggle_selected (M:BracketMatching S) (B:Finset α) (p:α×α) (hp:p∈M.arcs)
    (h:M.selected B) : M.selected (toggleArc B p) := by
  have hne:=ne_of_lt (M.ordered p hp)
  have htoggle:=toggle_endpoints B p hne (h.2 p hp)
  refine ⟨?_,?_⟩
  · intro x hx
    by_cases h1:x=p.1
    · subst x; exact mem_union_left _ (M.left_mem hp)
    · by_cases h2:x=p.2
      · subst x; exact mem_union_right _ (M.right_mem hp)
      · exact h.1 ((toggle_mem_same B p h1 h2).mp hx)
  · intro q hq
    by_cases he:q=p
    · subst q
      rw [htoggle.1,htoggle.2]
      have hh:=h.2 p hp
      tauto
    · have hh:=M.disjoint q hq p hp he
      rw [toggle_mem_same B p hh.1 hh.2.1,toggle_mem_same B p hh.2.2.1 hh.2.2.2]
      exact h.2 q hq

lemma toggle_card (B:Finset α) (p:α×α) (_hp:p.1≠p.2)
    (hb:p.1∈B ↔ p.2∉B) : (toggleArc B p).card=B.card := by
  unfold toggleArc
  by_cases h1:p.1∈B
  · have h2:=hb.mp h1
    rw [ite_eq_left h1,card_insert_of_notMem (fun h=>h2 (mem_of_mem_erase h)),card_erase_of_mem h1]
    have hc:=card_pos.mpr ⟨p.1,h1⟩
    omega
  · have h2:p.2∈B:=by by_contra hn; exact h1 (hb.mpr hn)
    rw [ite_eq_right h1,card_insert_of_notMem (fun h=>h1 (mem_of_mem_erase h)),card_erase_of_mem h2]
    have hc:=card_pos.mpr ⟨p.2,h2⟩
    omega

lemma toggle_invol (B:Finset α) (p:α×α) (hp:p.1≠p.2)
    (hb:p.1∈B ↔ p.2∉B) : toggleArc (toggleArc B p) p=B := by
  have hh:=toggle_endpoints B p hp hb
  have hb':p.1∈toggleArc B p ↔ p.2∉toggleArc B p:=by
    rw [hh.1,hh.2]
    tauto
  have hh':=toggle_endpoints (toggleArc B p) p hp hb'
  ext x
  by_cases h1:x=p.1
  · subst x; exact hh'.1.trans (not_congr hh.1) |>.trans not_not
  · by_cases h2:x=p.2
    · subst x; exact hh'.2.trans (not_congr hh.2) |>.trans not_not
    · exact (toggle_mem_same (toggleArc B p) p h1 h2).trans (toggle_mem_same B p h1 h2)

lemma toggle_sign (M:BracketMatching S) (B:Finset α) (p:α×α) (hp:p∈M.arcs)
    (_h:M.selected B) :
    (-1:ℚ)^((toggleArc B p)∩M.lefts).card = -(-1:ℚ)^(B∩M.lefts).card := by
  have hL:=M.left_mem hp
  have hR:=M.right_not_left hp
  by_cases h1:p.1∈B
  · have he:(toggleArc B p)∩M.lefts=(B∩M.lefts).erase p.1:=by
      ext x
      simp [toggleArc,h1,mem_inter,mem_insert,mem_erase]
      grind
    have hm:p.1∈B∩M.lefts:=mem_inter.mpr ⟨h1,hL⟩
    have hc:=card_pos.mpr ⟨p.1,hm⟩
    rw [he,card_erase_of_mem hm]
    have he':(B∩M.lefts).card=((B∩M.lefts).card-1)+1:=by omega
    conv_rhs => rw [he',pow_succ]
    ring
  · have he:(toggleArc B p)∩M.lefts=insert p.1 (B∩M.lefts):=by
      ext x
      simp [toggleArc,h1,mem_inter,mem_insert,mem_erase]
      grind
    rw [he,card_insert_of_notMem (fun h=>h1 (mem_inter.mp h).1),pow_succ]
    ring

lemma harmonicVec_mem (M:BracketMatching S) {r:ℕ} (hm:M.arcs.card=r) :
    M.harmonicVec (r:=r)∈Harmonic S r := by
  classical
  by_cases hr:0<r
  · rw [Harmonic,LinearMap.mem_ker]
    funext A
    rw [downMap_apply S r hr]
    let E:Finset (Layer S r):=univ.filter fun B=>A.val⊆B.val ∧ M.selected B.val
    have hsum:(∑ B:Layer S r,if A.val⊆B.val then M.harmonicVec B else 0)=∑ B∈E,M.harmonicVec B:=by
      unfold E
      rw [sum_filter]
      apply sum_congr rfl
      intro B _
      by_cases h1:A.val⊆B.val <;> by_cases h2:M.selected B.val <;> simp [h1,h2,harmonicVec]
    rw [hsum]
    obtain ⟨p,hp,hpa,hpb⟩:=M.missing_arc A.val (by rw [layer_card A,hm]; omega)
    let flip : ∀ B:Layer S r,B∈E→Layer S r := fun B hB=>
      let hsel:=((mem_filter.mp hB).2).2
      mkLayer ((M.toggle_selected B.val p hp hsel).1.trans (union_subset M.lefts_sub M.rights_sub))
       ((toggle_card B.val p (ne_of_lt (M.ordered p hp)) (hsel.2 p hp)).trans (layer_card B))
    have hf (B:Layer S r) (hB:B∈E) : flip B hB∈E := by
      have h:= (mem_filter.mp hB).2
      refine mem_filter.mpr ⟨mem_univ _,?_,M.toggle_selected _ _ hp h.2⟩
      intro x hx
      have h1:x≠p.1:=fun e=>hpa (e ▸ hx)
      have h2:x≠p.2:=fun e=>hpb (e ▸ hx)
      exact (toggle_mem_same B.val p h1 h2).mpr (h.1 hx)
    apply sum_involution flip
    · intro B hB
      have hs:= (mem_filter.mp hB).2.2
      have hs':=M.toggle_selected _ _ hp hs
      change M.harmonicVec B + M.harmonicVec (flip B hB)=0
      unfold harmonicVec
      rw [ite_eq_left hs,ite_eq_left (show M.selected (flip B hB).val from hs')]
      change (-1:ℚ)^(B.val∩M.lefts).card+(-1:ℚ)^((toggleArc B.val p)∩M.lefts).card=0
      rw [M.toggle_sign _ _ hp hs]
      ring
    · intro B hB _ he
      have he':=(congrArg Subtype.val he)
      change toggleArc B.val p=B.val at he'
      have ht:=toggle_endpoints B.val p (ne_of_lt (M.ordered p hp)) ((mem_filter.mp hB).2.2.2 p hp)
      rw [he'] at ht
      tauto
    · intro B hB
      apply Subtype.ext
      exact toggle_invol B.val p (ne_of_lt (M.ordered p hp)) ((mem_filter.mp hB).2.2.2 p hp)
    · exact hf
  · have he:r=0:=by omega
    rw [Harmonic,downMap,ite_eq_left he,LinearMap.ker_zero]
    exact Submodule.mem_top

lemma selected_card (M:BracketMatching S) (B:Finset α) (h:M.selected B) :
    B.card=M.arcs.card := by
  rw [←M.selected_image B h,card_image_of_injOn (M.chooseEnd_injective B)]

lemma selected_prefix_card (M:BracketMatching S) (B:Finset α) (h:M.selected B) (t:α) :
    (B.filter (·≤t)).card=(M.arcs.filter (fun p=>chooseEnd B p≤t)).card := by
  have he:(B.filter (·≤t))=(M.arcs.filter (fun p=>chooseEnd B p≤t)).image (chooseEnd B):=by
    conv_lhs => rw [←M.selected_image B h]
    ext x
    simp only [mem_image,mem_filter]
    constructor
    · rintro ⟨⟨p,hp,rfl⟩,hx⟩
      exact ⟨p,⟨hp,hx⟩,rfl⟩
    · rintro ⟨p,⟨hp,hx⟩,rfl⟩
      exact ⟨⟨p,hp,rfl⟩,hx⟩
  rw [he,card_image_of_injOn]
  intro p hp q hq heq
  exact M.chooseEnd_injective B (mem_filter.mp hp).1 (mem_filter.mp hq).1 heq

lemma chooseEnd_le_right (M:BracketMatching S) (B:Finset α) (p:α×α) (hp:p∈M.arcs) :
    chooseEnd B p≤p.2 := by
  unfold chooseEnd
  split
  · exact (M.ordered p hp).le
  · exact le_rfl

lemma left_le_chooseEnd (M:BracketMatching S) (B:Finset α) (p:α×α) (hp:p∈M.arcs) :
    p.1≤chooseEnd B p := by
  unfold chooseEnd
  split
  · exact le_rfl
  · exact (M.ordered p hp).le

lemma chooseEnd_rights (M:BracketMatching S) (p:α×α) (hp:p∈M.arcs) :
    chooseEnd M.rights p=p.2 := ite_eq_right (M.left_not_right hp)
lemma chooseEnd_lefts (M:BracketMatching S) (p:α×α) (hp:p∈M.arcs) :
    chooseEnd M.lefts p=p.1 := ite_eq_left (M.left_mem hp)

lemma selected_between (M:BracketMatching S) (B:Finset α) (h:M.selected B) (t:α) :
    (M.rights.filter (·≤t)).card ≤ (B.filter (·≤t)).card ∧
    (B.filter (·≤t)).card ≤ (M.lefts.filter (·≤t)).card := by
  rw [M.selected_prefix_card M.rights M.selected_rights,
      M.selected_prefix_card B h,M.selected_prefix_card M.lefts M.selected_lefts]
  constructor
  · apply card_le_card
    intro p hp
    have hh:=mem_filter.mp hp
    rw [M.chooseEnd_rights p hh.1] at hh
    exact mem_filter.mpr ⟨hh.1,(M.chooseEnd_le_right B p hh.1).trans hh.2⟩
  · apply card_le_card
    intro p hp
    have hh:=mem_filter.mp hp
    refine mem_filter.mpr ⟨hh.1,?_⟩
    rw [M.chooseEnd_lefts p hh.1]
    exact (M.left_le_chooseEnd B p hh.1).trans hh.2

lemma selected_weight_le (M:BracketMatching S) (B:Finset α) (h:M.selected B)
    (w:α→ℕ) (hw:StrictMono w) :
    (∑ x∈M.lefts,w x) ≤ (∑ x∈B,w x) ∧
    (∑ x∈B,w x) ≤ (∑ x∈M.rights,w x) := by
  rw [←M.selected_image B h,sum_image (M.chooseEnd_injective B)]
  rw [lefts,rights,sum_image,sum_image]
  · constructor
    · exact sum_le_sum (fun p hp=>hw.monotone (M.left_le_chooseEnd B p hp))
    · exact sum_le_sum (fun p hp=>hw.monotone (M.chooseEnd_le_right B p hp))
  · intro p hp q hq he
    by_contra hne
    exact (M.disjoint p hp q hq hne).2.2.2 he
  · intro p hp q hq he
    by_contra hne
    exact (M.disjoint p hp q hq hne).1 he

lemma selected_weight_lt_right (M:BracketMatching S) (B:Finset α) (h:M.selected B)
    (w:α→ℕ) (hw:StrictMono w) (hne:B≠M.rights) :
    (∑ x∈B,w x)<(∑ x∈M.rights,w x) := by
  have hex:∃ p∈M.arcs,p.1∈B:=by
    by_contra hh
    push Not at hh
    apply hne
    rw [←M.selected_image B h]
    exact image_congr (fun p hp=>ite_eq_right (hh p hp))
  obtain ⟨p,hp,hpB⟩:=hex
  rw [←M.selected_image B h,sum_image (M.chooseEnd_injective B),rights,sum_image]
  · apply sum_lt_sum
    · exact fun q hq=>hw.monotone (M.chooseEnd_le_right B q hq)
    · exact ⟨p,hp,by rw [chooseEnd,ite_eq_left hpB]; exact hw (M.ordered p hp)⟩
  · intro p hp q hq he
    by_contra hne
    exact (M.disjoint p hp q hq hne).2.2.2 he

lemma selected_complement (M:BracketMatching S) (B:Finset α) (h:M.selected B) :
    M.selected ((M.lefts∪M.rights)\B) := by
  refine ⟨sdiff_subset,?_⟩
  intro p hp
  have hL:=mem_union_left M.rights (M.left_mem hp)
  have hR:=mem_union_right M.lefts (M.right_mem hp)
  simp only [mem_sdiff,hL,hR,true_and]
  have hh:=h.2 p hp
  tauto

lemma selected_complement_sign (M:BracketMatching S) (B:Finset α) (_h:M.selected B) :
    (-1:ℚ)^((((M.lefts∪M.rights)\B)∩M.lefts).card) =
       (-1:ℚ)^M.arcs.card * (-1:ℚ)^(B∩M.lefts).card := by
  have he:((M.lefts∪M.rights)\B)∩M.lefts=M.lefts\(B∩M.lefts):=by
    ext x
    simp only [mem_inter,mem_sdiff,mem_union]
    tauto
  rw [he,card_sdiff_of_subset inter_subset_right]
  have hc:=card_le_card (inter_subset_right (s₁:=B) (s₂:=M.lefts))
  have hcard:M.arcs.card=((M.lefts.card-(B∩M.lefts).card)+(B∩M.lefts).card):=by
    rw [←M.lefts_card]
    omega
  conv_rhs => rw [hcard,pow_add,mul_assoc,←pow_add,←two_mul,pow_mul]
  norm_num

#print axioms harmonicVec_mem

end BracketMatching
end
end CapeZemel
