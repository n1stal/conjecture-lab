module
public import FSSBase
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Card

@[expose] public section
namespace FSS1986
open Finset
open scoped Classical

/-- Toggle exactly one binary coordinate. -/
def flipWord {α : Type*} [DecidableEq α] (w : α → Bool) (i : α) : α → Bool :=
  fun j => if j=i then !w j else w j

lemma selector_comp_comp {α : Type*} (w : α→Bool) : compWord (compWord w)=w := by
  funext j
  simp [compWord]

lemma selector_comp_inj {α : Type*} : Function.Injective (compWord : (α→Bool)→(α→Bool)) := by
  intro u v h
  have hh := congrArg compWord h
  simpa only [selector_comp_comp] using hh

lemma flipWord_flipWord {α : Type*} [DecidableEq α] (w : α→Bool) (i : α) :
    flipWord (flipWord w i) i=w := by
  funext j
  by_cases hj : j=i <;> simp [flipWord,hj]

lemma bool_eq_not_of_ne {a b : Bool} (h : a≠b) : a= !b := by
  cases a <;> cases b <;> simp_all

lemma bool_eq_third_of_ne {a b c : Bool} (hab : a≠b) (hac : a≠c) : b=c := by
  cases a <;> cases b <;> cases c <;> simp_all

/-- The half-cardinality property, stated without natural-number division. -/
theorem selector_card_twice {α : Type*} [Fintype α] [DecidableEq α]
    {H : Finset (α→Bool)} (hH : ComplementSelector H) :
    2*H.card = 2^Fintype.card α := by
  classical
  have himage : H.image compWord = Finset.univ \ H := by
    ext w
    constructor
    · intro hw
      obtain ⟨u,hu,he⟩ := Finset.mem_image.mp hw
      have hnu : compWord u∉H := (hH u).mp hu
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,by simpa only [he] using hnu⟩
    · intro hw
      have hnw := (Finset.mem_sdiff.mp hw).2
      refine Finset.mem_image.mpr ⟨compWord w,?_ ,selector_comp_comp w⟩
      exact (hH (compWord w)).mpr (by simpa only [selector_comp_comp] using hnw)
  have hc : (Finset.univ \ H).card=H.card := by
    rw [←himage,Finset.card_image_of_injective _ selector_comp_inj]
  have hs := Finset.card_sdiff_add_card_eq_card (show H⊆Finset.univ from Finset.subset_univ _)
  rw [hc,Finset.card_univ,Fintype.card_fun,Fintype.card_bool] at hs
  omega

/-- Essential means membership can be destroyed by toggling the coordinate. -/
def Essential {α : Type*} [Fintype α] [DecidableEq α]
    (H : Finset (α→Bool)) (i : α) : Prop :=
  ∃ u : α→Bool, u∈H ∧ flipWord u i∉H

noncomputable def essSet {α : Type*} [Fintype α] [DecidableEq α]
    (H : Finset (α→Bool)) : Finset α := Finset.univ.filter (Essential H)

@[simp] lemma mem_essSet {α : Type*} [Fintype α] [DecidableEq α]
    {H : Finset (α→Bool)} {i : α} : i∈essSet H ↔ Essential H i := by
  simp [essSet]

lemma mem_flip_iff_of_not_essential {α : Type*} [Fintype α] [DecidableEq α]
    {H : Finset (α→Bool)} {i : α} (hi : ¬Essential H i) (w : α→Bool) :
    w∈H ↔ flipWord w i∈H := by
  constructor
  · intro hw
    by_contra h
    exact hi ⟨w,hw,h⟩
  · intro hw
    by_contra h
    exact hi ⟨flipWord w i,hw,by rwa [flipWord_flipWord]⟩

private def blendWord {α : Type*} [DecidableEq α]
    (u v : α→Bool) (S : Finset α) : α→Bool := fun i => if i∈S then v i else u i

/-- Membership is invariant under changing any coordinates outside the essential set. -/
theorem mem_iff_of_equal_essential {α : Type*} [Fintype α] [DecidableEq α]
    {H : Finset (α→Bool)} {u v : α→Bool}
    (h : ∀i, Essential H i → u i=v i) : u∈H ↔ v∈H := by
  classical
  have hrec : ∀ S : Finset α, (∀i∈S, ¬Essential H i) →
      (blendWord u v S∈H ↔ u∈H) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      have he : blendWord u v (∅ : Finset α)=u := by
        funext i
        simp [blendWord]
      rw [he]
    | @insert a S ha ih =>
      intro hS
      have hna : ¬Essential H a := hS a (Finset.mem_insert_self _ _)
      have hrs := ih (fun i hi => hS i (Finset.mem_insert_of_mem hi))
      by_cases huv : u a=v a
      · have he : blendWord u v (insert a S)=blendWord u v S := by
          funext j
          by_cases hj : j=a
          · subst j; simp [blendWord,ha,huv]
          · simp [blendWord,hj]
        rw [he]
        exact hrs
      · have he : blendWord u v (insert a S)=flipWord (blendWord u v S) a := by
          funext j
          by_cases hj : j=a
          · subst j
            simp [blendWord,flipWord,ha,bool_eq_not_of_ne (Ne.symm huv)]
          · simp [blendWord,flipWord,hj]
        rw [he,←mem_flip_iff_of_not_essential hna]
        exact hrs
  let S : Finset α := Finset.univ.filter (fun i => u i≠v i)
  have hn : ∀i∈S, ¬Essential H i := by
    intro i hi he
    exact (Finset.mem_filter.mp hi).2 (h i he)
  have he : blendWord u v S=v := by
    funext i
    by_cases hi : u i=v i <;> simp [blendWord,S,hi]
  have hs := hrec S hn
  rw [he] at hs
  exact hs.symm

/-- A complement selector necessarily depends on at least one coordinate. -/
theorem selector_essential_nonempty {α : Type*} [Fintype α] [DecidableEq α]
    {H : Finset (α→Bool)} (hH : ComplementSelector H) : ∃i, Essential H i := by
  classical
  by_contra hne
  let w : α→Bool := fun _=>false
  have he : ∀i, Essential H i → w i=compWord w i := by
    intro i hi
    exact (hne ⟨i,hi⟩).elim
  have hh := mem_iff_of_equal_essential he (H:=H)
  have hc := hH w
  tauto

/-- For each essential coordinate one can find two selector words agreeing exactly there. -/
theorem selector_essential_witness {α : Type*} [Fintype α] [DecidableEq α]
    {H : Finset (α→Bool)} (hH : ComplementSelector H) {i : α} (hi : Essential H i) :
    ∃u∈H, ∃v∈H, ∀j, u j=v j ↔ j=i := by
  obtain ⟨u,hu,hnu⟩ := hi
  let v := compWord (flipWord u i)
  have hv : v∈H := (hH v).mpr (by simpa only [v,selector_comp_comp] using hnu)
  refine ⟨u,hu,v,hv,?_⟩
  intro j
  by_cases hj : j=i
  · subst j; simp [v,compWord,flipWord]
  · simp only [hj,iff_false,v,compWord,flipWord]
    cases u j <;> decide

/-- Any two words in a selector agree on an essential coordinate. -/
theorem selector_some_essential_agreement {α : Type*} [Fintype α] [DecidableEq α]
    {H : Finset (α→Bool)} (hH : ComplementSelector H) {u v : α→Bool}
    (hu : u∈H) (hv : v∈H) : ∃i, Essential H i ∧ u i=v i := by
  by_contra hn
  have he : ∀i, Essential H i → u i=compWord v i := by
    intro i hi
    apply bool_eq_not_of_ne
    intro hh
    exact hn ⟨i,hi,hh⟩
  have hmem := (mem_iff_of_equal_essential he (H:=H)).mp hu
  exact (hH v).mp hv hmem

/-- One or two essential coordinates force a dictator selector. -/
theorem selector_small_ess {α : Type*} [Fintype α] [DecidableEq α]
    {H : Finset (α→Bool)} (hH : ComplementSelector H) (hcard : (essSet H).card≤2) :
    ∃ i b, ∀w : α→Bool, w∈H ↔ w i=b := by
  classical
  obtain ⟨i,hi⟩ := selector_essential_nonempty hH
  obtain ⟨u,hu,v,hv,he⟩ := selector_essential_witness hH hi
  let b := u i
  have hvb : v i=b := ((he i).mpr rfl).symm
  have hwin : ∀w : α→Bool, w i=b → w∈H := by
    intro w hw
    by_cases hother : ∃j, Essential H j ∧ j≠i
    · obtain ⟨j,hj,hji⟩ := hother
      have hp : ({i,j}:Finset α)⊆essSet H := by
        intro k hk
        simp only [Finset.mem_insert,Finset.mem_singleton] at hk
        rcases hk with rfl|rfl <;> simp [hi,hj]
      have hpair : ({i,j}:Finset α).card=2 := by simp [Ne.symm hji]
      have hpeq : ({i,j}:Finset α)=essSet H :=
        Finset.eq_of_subset_of_card_le hp (by omega)
      have hlim : ∀k, Essential H k → k=i ∨ k=j := by
        intro k hk
        have hh : k∈essSet H := mem_essSet.mpr hk
        rw [←hpeq] at hh
        simpa only [Finset.mem_insert,Finset.mem_singleton] using hh
      by_cases huj : w j=u j
      · apply (mem_iff_of_equal_essential (H:=H) (u:=w) (v:=u) ?_).mpr hu
        intro k hk
        rcases hlim k hk with rfl|rfl
        · exact hw
        · exact huj
      · have hne : u j≠v j := fun h => hji ((he j).mp h)
        have hvj : w j=v j := (bool_eq_third_of_ne (Ne.symm huj) hne)
        apply (mem_iff_of_equal_essential (H:=H) (u:=w) (v:=v) ?_).mpr hv
        intro k hk
        rcases hlim k hk with rfl|rfl
        · exact hw.trans hvb.symm
        · exact hvj
    · apply (mem_iff_of_equal_essential (H:=H) (u:=w) (v:=u) ?_).mpr hu
      intro k hk
      have hki : k=i := by
        by_contra hn
        exact hother ⟨k,hk,hn⟩
      subst k
      exact hw
  refine ⟨i,b,?_⟩
  intro w
  constructor
  · intro hw
    by_contra hwb
    have hc : compWord w i=b := by
      simpa [compWord] using (bool_eq_not_of_ne (Ne.symm hwb)).symm
    exact (hH w).mp hw (hwin (compWord w) hc)
  · exact hwin w

end FSS1986
