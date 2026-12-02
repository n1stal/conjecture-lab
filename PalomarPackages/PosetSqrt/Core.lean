module
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Push
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Finset.Powerset
@[expose] public section

namespace SatSquare
inductive Base
  | row (i : ℕ)
  | col (i : ℕ)
  | extra (i : ℕ)
  | anchor
  deriving DecidableEq, Inhabited

inductive Axis | row | col | extra | anchor deriving DecidableEq, Inhabited

def axis : Base → Axis
  | .row _ => .row
  | .col _ => .col
  | .extra _ => .extra
  | .anchor => .anchor

def bLE (a b : Base) : Prop :=
  a = b ∨ (a = .anchor ∧ (b = .row 0 ∨ b = .col 0))

def disj : Base → Base → Prop
  | .row i, .row j => i ≠ j
  | .col i, .col j => i ≠ j
  | .extra i, .extra j => i ≠ j
  | .row _, .col _ => False
  | .col _, .row _ => False
  | .anchor, .anchor => False
  | .anchor, .row i => i ≠ 0
  | .anchor, .col i => i ≠ 0
  | .row i, .anchor => i ≠ 0
  | .col i, .anchor => i ≠ 0
  | _, _ => True

abbrev Model := Base × Bool

def mLE (a b : Model) : Prop :=
  match a.2,b.2 with
  | false,false => bLE a.1 b.1
  | true,true => bLE b.1 a.1
  | false,true => disj a.1 b.1
  | true,false => False

def mp : Model := (.anchor,false)
def mq : Model := (.anchor,true)

theorem axis_anchor {a : Base} : axis a = .anchor ↔ a = .anchor := by cases a <;> simp [axis]

theorem axis_nonanchor {a : Base} (h : a ≠ .anchor) :
    axis a = .row ∨ axis a = .col ∨ axis a = .extra := by cases a <;> simp_all [axis]

theorem disj_symm (a b : Base) : disj a b ↔ disj b a := by
  cases a <;> cases b <;> simp [disj,ne_comm]

theorem disj_same {a b : Base} (ha : a ≠ .anchor) (hb : b ≠ .anchor)
    (h : axis a = axis b) : disj a b ↔ a ≠ b := by
  cases a <;> cases b <;> simp_all [axis,disj]

theorem disj_diff {a b : Base} (ha : a ≠ .anchor) (hb : b ≠ .anchor)
    (h : axis a ≠ axis b) : disj a b ↔ (axis a = .extra ∨ axis b = .extra) := by
  cases a <;> cases b <;> simp_all [axis,disj]

theorem disj_extra_left {a b : Base} (ha : axis a = .extra) (hb : b ≠ .anchor)
    (hne : a ≠ b) : disj a b := by
  by_cases h : axis a = axis b
  · exact (disj_same (by intro q; subst a; simp [axis] at ha) hb h).2 hne
  · exact (disj_diff (by intro q; subst a; simp [axis] at ha) hb h).2 (Or.inl ha)

theorem disj_extra_right {a b : Base} (ha : a ≠ .anchor) (hb : axis b = .extra)
    (hne : a ≠ b) : disj a b :=
  (disj_symm _ _).mpr (disj_extra_left hb ha hne.symm)

theorem chain3_anchor {a b c : Model} (hab : a ≠ b) (hbc : b ≠ c)
    (h1 : mLE a b) (h2 : mLE b c) : a = mp ∨ c = mq := by
  rcases a with ⟨a,sa⟩
  rcases b with ⟨b,sb⟩
  rcases c with ⟨c,sc⟩
  cases sa <;> cases sb <;> cases sc <;> simp [mLE,bLE] at h1 h2
  · rcases h1 with e|e
    · exact False.elim (hab (by simp [e]))
    · exact Or.inl (by simp [mp,e.1])
  · rcases h1 with e|e
    · exact False.elim (hab (by simp [e]))
    · exact Or.inl (by simp [mp,e.1])
  · rcases h2 with e|e
    · exact False.elim (hbc (by simp [e]))
    · exact Or.inr (by simp [mq,e.1])
  · rcases h2 with e|e
    · exact False.elim (hbc (by simp [e]))
    · exact Or.inr (by simp [mq,e.1])

theorem upper_lt_target {a b : Model} (ha : a.2 = true) (hne : a ≠ b)
    (h : mLE a b) : b = mq := by
  rcases a with ⟨a,sa⟩; rcases b with ⟨b,sb⟩
  change sa = true at ha
  subst sa
  cases sb <;> simp [mLE,bLE] at h
  rcases h with e|e
  · exact False.elim (hne (by simp [e]))
  · simp [mq,e.1]

theorem lower_gt_source {a b : Model} (hb : b.2 = false) (hne : a ≠ b)
    (h : mLE a b) : a = mp := by
  rcases a with ⟨a,sa⟩; rcases b with ⟨b,sb⟩
  change sb = false at hb
  subst sb
  cases sa <;> simp [mLE,bLE] at h
  rcases h with e|e
  · exact False.elim (hne (by simp [e]))
  · simp [mp,e.1]

/- The fixed forbidden family consists of all isomorphism types of posets
   on at most 45 points having UCTP but not embedding in the model. -/
abbrev Fam (α : Type*) := Finset (Finset α)

def cmp {α : Type*} (A B : Finset α) : Prop := A ⊆ B ∨ B ⊆ A

def uctp {α : Type*} (F : Fam α) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ⊂ B →
    (¬ ∃ C ∈ F, A ⊂ C ∧ C ⊂ B) →
    ∃ C ∈ F, C ≠ A ∧ C ≠ B ∧
      ((cmp A C ∧ ¬ cmp B C) ∨ (¬ cmp A C ∧ cmp B C))

def embeds {α : Type*} (F : Fam α) : Prop :=
  ∃ f : ↥F → Model, Function.Injective f ∧
    ∀ A B : ↥F, (A : Finset α) ⊆ (B : Finset α) ↔ mLE (f A) (f B)

def bad {α : Type*} (F : Fam α) : Prop :=
  F.card ≤ 45 ∧ uctp F ∧ ¬ embeds F

def free {α : Type*} (F : Fam α) : Prop :=
  ∀ W ⊆ F, ¬ bad W

def saturated {α : Type*} [DecidableEq α] (F : Fam α) : Prop :=
  free F ∧ ∀ X, X ∉ F → ¬ free (insert X F)

theorem embeds_mono {α : Type*} {F H : Fam α} (h : H ⊆ F)
    (he : embeds F) : embeds H := by
  obtain ⟨f,hf,hrel⟩ := he
  let g : ↥H → ↥F := fun A => ⟨A.1,h A.2⟩
  refine ⟨f ∘ g,?_,?_⟩
  · exact hf.comp (fun _ _ q => Subtype.ext (congrArg (fun x : ↥F => x.1) q))
  · intro A B
    exact hrel (g A) (g B)

theorem free_of_embeds {α : Type*} {F : Fam α} (he : embeds F) : free F :=
  fun _W hW hb => hb.2.2 (embeds_mono hW he)

/-- The singleton one-sided difference property holds for every saturated
    family with a UCTP forbidden class, regardless of the model. -/
theorem singleton_difference {α : Type*} [DecidableEq α] {F : Fam α}
    (hF : saturated F) (i : α) :
    ∃ A ∈ F, ∃ B ∈ F, ∀ j, j ∈ A ∧ j ∉ B ↔ j = i := by
  classical
  by_contra! hno
  have hne : F.Nonempty := by
    by_contra hempty
    have he : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hempty
    apply hF.2 ∅ (by simp [he])
    intro W hW
    have hh : W ⊆ ({∅} : Fam α) := by simpa [he] using hW
    intro hb
    apply hb.2.2
    refine ⟨fun _ => mp,?_,?_⟩
    · intro a b q
      apply Subtype.ext
      have ha := Finset.mem_singleton.mp (hh a.2)
      have hb' := Finset.mem_singleton.mp (hh b.2)
      exact ha.trans hb'.symm
    · intro a b
      have ha := Finset.mem_singleton.mp (hh a.2)
      have hb' := Finset.mem_singleton.mp (hh b.2)
      simp [ha,hb',mLE,mp,bLE]
  have noPair : ∀ A ∈ F, ∀ B ∈ F, i ∈ A → i ∉ B → ¬ (∀ j ∈ A, j ≠ i → j ∈ B) := by
    intro A hA B hB hiA hiB h
    obtain ⟨j,hj⟩ := hno A hA B hB
    rcases hj with ⟨⟨ha,hb⟩,hji⟩ | ⟨himp,rfl⟩
    · exact hb (h j ha hji)
    · exact hiB (himp hiA)
  -- A new cover twin of an existing member cannot create a forbidden UCTP poset.
  have twinSafe : ∀ A ∈ F, ∀ X, X ∉ F → cmp A X →
      (∀ B ∈ F, B ≠ A → (X ⊆ B ↔ A ⊆ B) ∧ (B ⊆ X ↔ B ⊆ A)) →
      free (insert X F) := by
    intro A hA X hX hcmp hrel W hW hb
    by_cases hXW : X ∈ W
    · by_cases hAW : A ∈ W
      · rcases hcmp with hAX|hXA
        · have hstrict : A ⊂ X := Finset.ssubset_iff_subset_ne.mpr ⟨hAX,fun e => hX (e ▸ hA)⟩
          have hcover : ¬ ∃ C ∈ W, A ⊂ C ∧ C ⊂ X := by
            rintro ⟨C,hC,hAC,hCX⟩
            have hCF : C ∈ F := by
              rcases Finset.mem_insert.mp (hW hC) with e|e
              · subst C; exact False.elim ((Finset.ssubset_iff_subset_ne.mp hCX).2 rfl)
              · exact e
            have hCA : C ≠ A := (Finset.ssubset_iff_subset_ne.mp hAC).2.symm
            have hsub := (hrel C hCF hCA).2.mp (Finset.ssubset_iff_subset_ne.mp hCX).1
            exact (Finset.ssubset_iff_subset_ne.mp hAC).2 (Finset.Subset.antisymm (Finset.ssubset_iff_subset_ne.mp hAC).1 hsub)
          obtain ⟨C,hC,hCA,hCX,hcontra⟩ := hb.2.1 A hAW X hXW hstrict hcover
          have hCF : C ∈ F := (Finset.mem_insert.mp (hW hC)).resolve_left hCX
          have hr := hrel C hCF hCA
          have hiff : cmp A C ↔ cmp X C := or_congr hr.1.symm hr.2.symm
          exact hcontra.elim (fun h => h.2 (hiff.mp h.1)) (fun h => h.1 (hiff.mpr h.2))
        · have hstrict : X ⊂ A := Finset.ssubset_iff_subset_ne.mpr ⟨hXA,fun e => hX (e.symm ▸ hA)⟩
          have hcover : ¬ ∃ C ∈ W, X ⊂ C ∧ C ⊂ A := by
            rintro ⟨C,hC,hXC,hCA⟩
            have hCF : C ∈ F := (Finset.mem_insert.mp (hW hC)).resolve_left
              (Finset.ssubset_iff_subset_ne.mp hXC).2.symm
            have hn : C ≠ A := (Finset.ssubset_iff_subset_ne.mp hCA).2
            have hsub := (hrel C hCF hn).1.mp (Finset.ssubset_iff_subset_ne.mp hXC).1
            exact hn (Finset.Subset.antisymm (Finset.ssubset_iff_subset_ne.mp hCA).1 hsub)
          obtain ⟨C,hC,hCX,hCA,hcontra⟩ := hb.2.1 X hXW A hAW hstrict hcover
          have hCF : C ∈ F := (Finset.mem_insert.mp (hW hC)).resolve_left hCX
          have hr := hrel C hCF hCA
          have hiff : cmp X C ↔ cmp A C := or_congr hr.1 hr.2
          exact hcontra.elim (fun h => h.2 (hiff.mp h.1)) (fun h => h.1 (hiff.mpr h.2))
      · -- Replace X by A in the forbidden pattern.
        let W' := insert A (W.erase X)
        let f : ↥W → ↥W' := fun B => if he : B.1 = X then ⟨A,Finset.mem_insert_self _ _⟩
          else ⟨B.1,Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨he,B.2⟩)⟩
        have hfi : Function.Injective f := by
          intro a b eq
          apply Subtype.ext
          by_cases ha : a.1 = X <;> by_cases hb' : b.1 = X
          · exact ha.trans hb'.symm
          · have hv := congrArg Subtype.val eq
            simp [f,ha,hb'] at hv
            exact False.elim (hAW (hv ▸ b.2))
          · have hv := congrArg Subtype.val eq
            simp [f,ha,hb'] at hv
            exact False.elim (hAW (hv.symm ▸ a.2))
          · simpa [f,ha,hb'] using congrArg Subtype.val eq
        have hfs : Function.Surjective f := by
          intro B
          rcases Finset.mem_insert.mp B.2 with h|h
          · refine ⟨⟨X,hXW⟩,Subtype.ext ?_⟩
            simp [f,h]
          · refine ⟨⟨B.1,(Finset.mem_erase.mp h).2⟩,Subtype.ext ?_⟩
            simp [f,(Finset.mem_erase.mp h).1]
        have hff : ∀ a b : ↥W, a.1 ⊆ b.1 ↔ (f a).1 ⊆ (f b).1 := by
          intro a b
          by_cases ha : a.1=X <;> by_cases hb' : b.1=X
          · simp [f,ha,hb']
          · have hr := hrel b.1 ((Finset.mem_insert.mp (hW b.2)).resolve_left hb') (fun q => hAW (q ▸ b.2))
            simpa [f,ha,hb'] using hr.1
          · have hr := hrel a.1 ((Finset.mem_insert.mp (hW a.2)).resolve_left ha) (fun q => hAW (q ▸ a.2))
            simpa [f,ha,hb'] using hr.2
          · simp [f,ha,hb']
        have hcard : W'.card ≤ 45 := by
          have hc := Fintype.card_congr (Equiv.ofBijective f ⟨hfi,hfs⟩)
          simpa using (show Fintype.card ↥W' ≤ 45 from by simpa [← hc] using hb.1)
        have hUCTP : uctp W' := by
          intro a ha b hb' hab hcover
          obtain ⟨a',hea⟩ := hfs ⟨a,ha⟩
          obtain ⟨b',heb⟩ := hfs ⟨b,hb'⟩
          have hsub : a'.1 ⊂ b'.1 := by
            apply Finset.ssubset_iff_subset_ne.mpr
            refine ⟨(hff a' b').mpr (by simpa [hea,heb] using (Finset.ssubset_iff_subset_ne.mp hab).1),?_⟩
            intro he
            have he' : a'=b' := Subtype.ext he
            rw [he'] at hea
            have eq : a=b := congrArg Subtype.val (hea.symm.trans heb)
            exact (Finset.ssubset_iff_subset_ne.mp hab).2 eq
          have hc : ¬ ∃ C ∈ W, a'.1 ⊂ C ∧ C ⊂ b'.1 := by
            rintro ⟨C,hC,haC,hCb⟩
            apply hcover
            let c : ↥W := ⟨C,hC⟩
            refine ⟨(f c).1,(f c).2,?_,?_⟩
            · apply Finset.ssubset_iff_subset_ne.mpr
              refine ⟨by simpa [hea] using (hff a' c).mp (Finset.ssubset_iff_subset_ne.mp haC).1,?_⟩
              intro he
              have he' : f a'=f c := Subtype.ext (by simpa [hea] using he)
              exact (Finset.ssubset_iff_subset_ne.mp haC).2 (congrArg Subtype.val (hfi he'))
            · apply Finset.ssubset_iff_subset_ne.mpr
              refine ⟨by simpa [heb] using (hff c b').mp (Finset.ssubset_iff_subset_ne.mp hCb).1,?_⟩
              intro he
              have he' : f c=f b' := Subtype.ext (by simpa [heb] using he)
              exact (Finset.ssubset_iff_subset_ne.mp hCb).2 (congrArg Subtype.val (hfi he'))
          obtain ⟨C,hC,hCa,hCb,hcmp⟩ := hb.2.1 _ a'.2 _ b'.2 hsub hc
          let c : ↥W := ⟨C,hC⟩
          refine ⟨(f c).1,(f c).2,?_,?_,?_⟩
          · intro he
            exact hCa (congrArg Subtype.val (hfi (show f c = f a' from Subtype.ext (by simpa [hea] using he))))
          · intro he
            exact hCb (congrArg Subtype.val (hfi (show f c = f b' from Subtype.ext (by simpa [heb] using he))))
          · have haiff : cmp a'.1 c.1 ↔ cmp a (f c).1 := by
              exact or_congr (by simpa [hea] using hff a' c) (by simpa [hea] using hff c a')
            have hbiff : cmp b'.1 c.1 ↔ cmp b (f c).1 := by
              exact or_congr (by simpa [heb] using hff b' c) (by simpa [heb] using hff c b')
            exact hcmp.elim (fun h => Or.inl ⟨haiff.mp h.1,fun h' => h.2 (hbiff.mpr h')⟩)
              (fun h => Or.inr ⟨fun h' => h.1 (haiff.mpr h'),hbiff.mp h.2⟩)
        have hnEmb : ¬ embeds W' := by
          rintro ⟨g,hg,hgrel⟩
          exact hb.2.2 ⟨g ∘ f,hg.comp hfi,fun a b => (hff a b).trans (hgrel (f a) (f b))⟩
        apply hF.1 W' _ ⟨hcard,hUCTP,hnEmb⟩
        intro C hC
        rcases Finset.mem_insert.mp hC with e|e
        · simpa [e] using hA
        · have hne := (Finset.mem_erase.mp e).1
          exact (Finset.mem_insert.mp (hW (Finset.mem_erase.mp e).2)).resolve_left hne
    · exact hF.1 W (fun C hC => (Finset.mem_insert.mp (hW hC)).resolve_left (fun e => hXW (e ▸ hC))) hb
  by_cases hex : ∃ A ∈ F, i ∈ A
  · let H := F.filter (fun A => i ∈ A)
    have hH : H.Nonempty := by
      rcases hex with ⟨A,hA,hi⟩
      exact ⟨A, Finset.mem_filter.mpr ⟨hA,hi⟩⟩
    obtain ⟨A,hAH,hmin⟩ := Finset.exists_min_image H Finset.card hH
    have hm := Finset.mem_filter.mp hAH
    have hA : A ∈ F := hm.1
    have hi : i ∈ A := hm.2
    let X := A.erase i
    have hxi : i ∉ X := by simp [X]
    have hx : X ∉ F := fun h => noPair A hA X h hi hxi (fun j hj hji => Finset.mem_erase.mpr ⟨hji,hj⟩)
    apply hF.2 X hx
    apply twinSafe A hA X hx (Or.inr (Finset.erase_subset _ _))
    intro B hB hBA
    constructor
    · constructor
      · intro h
        by_cases hiB : i ∈ B
        · intro j hj
          by_cases e : j=i
          · simpa [e] using hiB
          · exact h (Finset.mem_erase.mpr ⟨e,hj⟩)
        · exact False.elim (noPair A hA B hB hi hiB (fun j hj hji => h (Finset.mem_erase.mpr ⟨hji,hj⟩)))
      · exact fun h => (Finset.erase_subset _ _).trans h
    · constructor
      · exact fun h => h.trans (Finset.erase_subset _ _)
      · intro h
        by_cases hiB : i ∈ B
        · have hBH : B ∈ H := Finset.mem_filter.mpr ⟨hB,hiB⟩
          exact False.elim (hBA (Finset.eq_of_subset_of_card_le h (hmin B hBH)))
        · exact fun j hj => Finset.mem_erase.mpr ⟨fun e => hiB (e ▸ hj),h hj⟩
  · push Not at hex
    obtain ⟨A,hA,hmax⟩ := Finset.exists_max_image F Finset.card hne
    let X := insert i A
    have hx : X ∉ F := fun h => hex X h (Finset.mem_insert_self _ _)
    apply hF.2 X hx
    apply twinSafe A hA X hx (Or.inl (Finset.subset_insert _ _))
    intro B hB hBA
    constructor
    · constructor
      · exact fun h => (Finset.subset_insert _ _).trans h
      · intro h
        exact False.elim (hBA (Finset.eq_of_subset_of_card_le h (hmax B hB)).symm)
    · constructor
      · intro h j hj
        rcases Finset.mem_insert.mp (h hj) with e|e
        · exact False.elim (hex B hB (e ▸ hj))
        · exact e
      · exact fun h => h.trans (Finset.subset_insert _ _)

theorem card_lower {α : Type*} [Fintype α] [DecidableEq α]
    (F : Fam α) (hF : saturated F) : Fintype.card α ≤ F.card ^ 2 := by
  classical
  choose A hA B hB hdiff using fun i : α => singleton_difference hF i
  let f : α → ↥F × ↥F := fun i => (⟨A i,hA i⟩,⟨B i,hB i⟩)
  have hi : Function.Injective f := by
    intro i j h
    have ha : A i = A j := congrArg (fun q : ↥F × ↥F => q.1.1) h
    have hb : B i = B j := congrArg (fun q : ↥F × ↥F => q.2.1) h
    have hh := (hdiff i i).mpr rfl
    rw [ha,hb] at hh
    exact (hdiff j i).mp hh
  have h := Fintype.card_le_of_injective f hi
  simpa [pow_two] using h

end SatSquare
