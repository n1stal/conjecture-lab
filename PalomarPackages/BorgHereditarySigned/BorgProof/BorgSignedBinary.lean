module

public import BorgProof.BorgSignedStrict
public import Mathlib.Data.Finset.Card

@[expose] public section

/-! Actual nonstar maximum in the exceptional binary signed system. The
majority construction is the one appearing in Borg's original discussion. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace BorgSigned
namespace Binary

open Finset Product ANOVA Model Energy Strict
open scoped BigOperators

variable {α κ : Type*} [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ]
variable [AddGroup κ]

def carrier (F : Base α) (i : α) : Family α κ :=
  (signed F).filter fun p => i∈support p

def marked (T : Finset α) (p : Row α κ) : Finset α :=
  T.filter fun u => (u,0)∈p

def majority (F : Base α) (i : α) (T : Finset α) : Family α κ :=
  (carrier F i).filter fun p => 2≤(marked T p).card

lemma binary_labels (h₂ : Fintype.card κ=2) {t : κ} (ht : t≠0) (a : κ) :
    a=0 ∨ a=t := by
  have h : ({(0:κ),t}:Finset κ)=(Finset.univ:Finset κ) := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simp [h₂,ht,Ne.symm ht]
  have ha : a∈({(0:κ),t}:Finset κ) := h.symm ▸ Finset.mem_univ a
  simpa using ha

lemma binary_double_zero (h₂ : Fintype.card κ=2) {t : κ} (ht : t≠0) : t+t=0 := by
  rcases binary_labels h₂ ht (t+t) with h|h
  · exact h
  · exfalso
    apply ht
    exact add_left_cancel (show t+t=t+0 by simpa using h)

lemma binary_flip_label (h₂ : Fintype.card κ=2) {t : κ} (ht : t≠0) (a : κ) :
    t+a=0 ↔ a≠0 := by
  rcases binary_labels h₂ ht a with h|h
  · subst a
    simp [ht]
  · subst a
    simp [ht,binary_double_zero h₂ ht]

lemma binary_involution (h₂ : Fintype.card κ=2) {t : κ} (ht : t≠0) :
    Function.Involutive (fun p : Row α κ => translate p t) := by
  intro p
  change translate (translate p t) t=p
  unfold translate
  rw [Finset.image_image]
  have h : (fun x : α×κ => (x.1,t+(t+x.2)))=id := by
    funext x
    rw [←add_assoc,binary_double_zero h₂ ht,zero_add]
    rfl
  change p.image (fun x : α×κ => (x.1,t+(t+x.2)))=p
  rw [h,Finset.image_id]

lemma translate_preserves {F : Base α} {p : Row α κ} (hp : p∈signed F) (t : κ) :
    translate p t∈signed F ∧ support (translate p t)=support p := by
  obtain ⟨hF,hN,hB⟩ := mem_signed.mp hp
  have ht := translate_base hB t
  have hs := support_of_base ht
  exact ⟨mem_signed.mpr (by rw [hs]; exact ⟨hF,hN,ht⟩),hs⟩

lemma carrier_flip {F : Base α} {i : α} {p : Row α κ}
    (hp : p∈carrier F i) (t : κ) : translate p t∈carrier F i := by
  obtain ⟨hp',hi⟩ := Finset.mem_filter.mp hp
  obtain ⟨ht',hs⟩ := translate_preserves hp' t
  exact Finset.mem_filter.mpr ⟨ht',by rwa [hs]⟩

lemma flip_zero_iff (h₂ : Fintype.card κ=2) {t : κ} (ht : t≠0)
    {F : Base α} {p : Row α κ} (hp : p∈signed F) (u : α) (hu : u∈support p) :
    (u,0)∈translate p t ↔ (u,0)∉p := by
  have hB := (mem_signed.mp hp).2.2
  obtain ⟨x,hx⟩ := mem_baseGraphs.mp hB
  calc
    (u,0)∈translate p t ↔ u∈support p ∧ t+x u=0 := by rw [←hx,translate_graph,mem_graph,support_graph]
    _ ↔ x u≠0 := by simp [hu,binary_flip_label h₂ ht]
    _ ↔ (u,0)∉p := by
      have hm : (u,0)∈p ↔ u∈support p ∧ x u=0 := by
        nth_rw 1 [←hx]
        exact mem_graph _ _ _ _
      simp [hm,hu]

lemma split_half {ι : Type*} [DecidableEq ι] (C : Finset ι) (P : ι→Prop)
    [DecidablePred P] (f : ι→ι) (hf : Function.Involutive f)
    (hc : ∀ x∈C, f x∈C) (hp : ∀ x∈C, P (f x)↔¬P x) :
    2*(C.filter P).card=C.card := by
  classical
  have he : (C.filter P).image f = C.filter fun x => ¬P x := by
    ext y
    constructor
    · intro h
      rcases Finset.mem_image.mp h with ⟨x,hx,rfl⟩
      rcases Finset.mem_filter.mp hx with ⟨hx,hP⟩
      apply Finset.mem_filter.mpr
      refine ⟨hc x hx,?_⟩
      have hh := hp (f x) (hc x hx)
      rw [hf x] at hh
      exact (hh.mp hP)
    · intro h
      rcases Finset.mem_filter.mp h with ⟨hy,hP⟩
      exact Finset.mem_image.mpr ⟨f y,Finset.mem_filter.mpr ⟨hc y hy,(hp y hy).mpr hP⟩,hf y⟩
  have hcard := (Finset.card_image_of_injOn (f:=f) hf.injective.injOn :
    ((C.filter P).image f).card=(C.filter P).card)
  rw [he] at hcard
  have hsum := Finset.card_filter_add_card_filter_not (s:=C) P
  omega

lemma carrier_star (F : Base α) (i : α) :
    (carrier (κ:=κ) F i).filter (fun p => (i,0)∈p)=star F i (0:κ) := by
  ext p
  constructor
  · intro hp
    rcases Finset.mem_filter.mp hp with ⟨hp,hm⟩
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1,hm⟩
  · intro hp
    rcases Finset.mem_filter.mp hp with ⟨hp,hm⟩
    have hi : i∈support p := Finset.mem_image.mpr ⟨(i,0),hm,rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hp,hi⟩,hm⟩

lemma carrier_twice_star (h₂ : Fintype.card κ=2) {t : κ} (ht : t≠0)
    (F : Base α) (i : α) :
    2*(star F i (0:κ)).card=(carrier (κ:=κ) F i).card := by
  rw [←carrier_star]
  apply split_half _ _ (fun p => translate p t) (binary_involution h₂ ht)
  · exact fun p hp => carrier_flip hp t
  · intro p hp
    exact flip_zero_iff h₂ ht (Finset.mem_filter.mp hp).1 i (Finset.mem_filter.mp hp).2

lemma majority_flip (h₂ : Fintype.card κ=2) {t : κ} (ht : t≠0)
    {F : Base α} {i : α} {T : Finset α} (hT : T.card=3)
    (hinc : ∀ p∈carrier (κ:=κ) F i, T⊆support p)
    {p : Row α κ} (hp : p∈carrier F i) :
    (2≤(marked T (translate p t)).card) ↔ ¬(2≤(marked T p).card) := by
  have he : marked T (translate p t)=T.filter fun u => (u,0)∉p := by
    ext u
    unfold marked
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hu,hm⟩
      exact ⟨hu,(flip_zero_iff h₂ ht (Finset.mem_filter.mp hp).1 u (hinc p hp hu)).mp hm⟩
    · rintro ⟨hu,hm⟩
      exact ⟨hu,(flip_zero_iff h₂ ht (Finset.mem_filter.mp hp).1 u (hinc p hp hu)).mpr hm⟩
  rw [he]
  have hsum := Finset.card_filter_add_card_filter_not (s:=T)
    (fun u => (u,(0:κ))∈p)
  change (marked T p).card+(T.filter fun u => (u,0)∉p).card=T.card at hsum
  omega

lemma majority_twice (h₂ : Fintype.card κ=2) {t : κ} (ht : t≠0)
    {F : Base α} {i : α} {T : Finset α} (hT : T.card=3)
    (hinc : ∀ p∈carrier (κ:=κ) F i, T⊆support p) :
    2*(majority (κ:=κ) F i T).card=(carrier (κ:=κ) F i).card := by
  unfold majority
  apply split_half _ _ (fun p => translate p t) (binary_involution h₂ ht)
  · exact fun p hp => carrier_flip hp t
  · exact fun p hp => majority_flip h₂ ht hT hinc hp

lemma majority_intersecting {F : Base α} {i : α} {T : Finset α} (hT : T.card=3) :
    Intersecting (majority (κ:=κ) F i T) := by
  intro p hp r hr
  have hp2 := (Finset.mem_filter.mp hp).2
  have hr2 := (Finset.mem_filter.mp hr).2
  have hnon : (marked T p∩marked T r).Nonempty :=
    Finset.inter_nonempty_of_card_lt_card_add_card
      (Finset.filter_subset _ _) (Finset.filter_subset _ _) (by omega)
  obtain ⟨u,hu⟩ := hnon
  rcases Finset.mem_inter.mp hu with ⟨hup,hur⟩
  exact ⟨(u,0),Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hup).2,(Finset.mem_filter.mp hur).2⟩⟩

lemma triple_card {i j l : α} (hij : i≠j) (hil : i≠l) (hjl : j≠l) :
    ({i,j,l}:Finset α).card=3 := by simp [hij,hil,hjl]

lemma no_star_majority {F : Base α} {i : α} {T : Finset α} (hT : T.card=3)
    (hA : ∃ A∈F, i∈A ∧ T⊆A)
    {t : κ} (ht : t≠0) : ¬IsStar F (majority (κ:=κ) F i T) := by
  rintro ⟨u,b,he⟩
  obtain ⟨A,hAF,hiA,hTA⟩ := hA
  let x : Word α κ := fun j => if j=u ∧ b=0 then t else 0
  let p := graph A x
  have hpB : p∈baseGraphs A := mem_baseGraphs.mpr ⟨x,rfl⟩
  have hs : support p=A := support_of_base hpB
  have hpS : p∈signed F := mem_signed.mpr (by rw [hs]; exact ⟨hAF,⟨i,hiA⟩,hpB⟩)
  have hpC : p∈carrier F i := Finset.mem_filter.mpr ⟨hpS,by rwa [hs]⟩
  have hsub : T.erase u⊆marked T p := by
    intro j hj
    rcases Finset.mem_erase.mp hj with ⟨hju,hjT⟩
    apply Finset.mem_filter.mpr
    refine ⟨hjT,?_⟩
    exact (mem_graph _ _ _ _).mpr ⟨hTA hjT,by simp [x,hju]⟩
  have hcard : 2≤(T.erase u).card := by
    by_cases hm : u∈T
    · rw [Finset.card_erase_of_mem hm,hT]
    · simp [Finset.erase_eq_of_notMem hm,hT]
  have hpM : p∈majority F i T := Finset.mem_filter.mpr
    ⟨hpC,hcard.trans (Finset.card_le_card hsub)⟩
  have hbad : (u,b)∉p := by
    intro hm
    have hb := ((mem_graph _ _ _ _).mp hm).2
    by_cases h : b=0
    · simp [x,h,ht] at hb
    · simp [x,h,Ne.symm h] at hb
  rw [he] at hpM
  exact hbad (Finset.mem_filter.mp hpM).2

/-- The exact exceptional binary case has an intersecting maximum which is
not any signed star. -/
theorem exceptional_witness (hq : (2:ℚ)≤q κ) (F : Base α)
    (hE : Exceptional (κ:=κ) F) :
    ∃ I : Family α κ, I⊆signed F ∧ Intersecting I ∧
      I.card=largestStar (κ:=κ) F ∧ ¬IsStar F I := by
  obtain ⟨h₂,hM,i,j,l,hij,hil,hjl,hijI,hilI,hMi⟩ := hE
  obtain ⟨t,ht⟩ := exists_nonzero_label hq
  let T : Finset α := {i,j,l}
  have hT : T.card=3 := triple_card hij hil hjl
  have hincA (A : Finset α) (hAF : A∈F) (hiA : i∈A) : T⊆A := by
    have hjA := (hijI A hAF).mp hiA
    have hlA := (hilI A hAF).mp hiA
    intro u hu
    simp only [T,Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with rfl|rfl|rfl
    · exact hiA
    · exact hjA
    · exact hlA
  have hinc : ∀ p∈carrier (κ:=κ) F i, T⊆support p := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp,hi⟩
    exact hincA _ (mem_signed.mp hp).1 hi
  have hA : ∃ A∈F, i∈A ∧ T⊆A := by
    have hnon : (star F i (0:κ)).Nonempty := Finset.card_pos.mp (hMi.symm ▸ hM)
    obtain ⟨p,hp⟩ := hnon
    rcases Finset.mem_filter.mp hp with ⟨hp,hm⟩
    have hi : i∈support p := Finset.mem_image.mpr ⟨(i,0),hm,rfl⟩
    have hF := (mem_signed.mp hp).1
    exact ⟨support p,hF,hi,hincA _ hF hi⟩
  let I := majority (κ:=κ) F i T
  have h1 := majority_twice h₂ ht hT hinc
  have h2 := carrier_twice_star h₂ ht F i
  rw [hMi] at h2
  have hcard : I.card=largestStar (κ:=κ) F := by change 2*I.card=_ at h1; omega
  refine ⟨I,?_,majority_intersecting hT,hcard,no_star_majority hT hA ht⟩
  exact Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _)

/-- Entire strict classification on any nonvoid signed system. -/
theorem strict_iff_not_exceptional (hq : (2:ℚ)≤q κ) (F : Base α)
    (hM : 0<largestStar (κ:=κ) F) :
    StrictEKR (κ:=κ) F ↔ ¬Exceptional (κ:=κ) F := by
  constructor
  · intro hs he
    obtain ⟨I,hsub,hI,hcard,hnot⟩ := exceptional_witness hq F he
    exact hnot (hs I hsub hI hcard)
  · intro hno I hsub hI he
    exact maximum_is_star hq hsub hI he hM hno

end Binary
end BorgSigned
