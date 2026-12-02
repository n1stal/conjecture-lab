module
public import Core
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Piecewise
@[expose] public section
namespace SatSquare

abbrev Ground (s r : ℕ) := Sum (Fin s × Fin s) (Fin r)

def valid (s r : ℕ) : Base → Prop
  | .row i => i < s
  | .col i => i < s
  | .extra i => i < r
  | .anchor => True

def inside {s r : ℕ} : Base → Ground s r → Prop
  | .row i, .inl (x,_) => x.val=i
  | .col i, .inl (_,y) => y.val=i
  | .extra i, .inr x => x.val=i
  | .anchor, .inl (x,y) => x.val=0 ∧ y.val=0
  | _,_ => False

instance {s r : ℕ} (a : Base) (x : Ground s r) : Decidable (inside a x) :=
  by cases a <;> cases x <;> simp [inside] <;> infer_instance

def block {s r : ℕ} (a : Base) : Finset (Ground s r) :=
  Finset.univ.filter (inside a)

@[simp] theorem mem_block {s r : ℕ} {a : Base} {x : Ground s r} :
    x ∈ block a ↔ inside a x := by simp [block]

def real {s r : ℕ} (a : Model) : Finset (Ground s r) :=
  if a.2 then (block a.1)ᶜ else block a.1

@[simp] theorem real_lo {s r : ℕ} (a : Base) :
    real (s:=s) (r:=r) (a,false) = block a := rfl
@[simp] theorem real_hi {s r : ℕ} (a : Base) :
    real (s:=s) (r:=r) (a,true) = (block a)ᶜ := rfl

theorem notval {s : ℕ} (hs : 3 ≤ s) (i : ℕ) : ∃ x : Fin s, x.val ≠ i := by
  by_cases h : i=0
  · exact ⟨⟨1,by omega⟩,by simp [h]⟩
  · exact ⟨⟨0,by omega⟩,Ne.symm h⟩

theorem block_nonempty {s r : ℕ} (hs : 3 ≤ s) {a : Base} (ha : valid s r a) :
    (block (s:=s) (r:=r) a).Nonempty := by
  cases a with
  | row i => exact ⟨.inl (⟨i,ha⟩,⟨0,by omega⟩),by simp [inside]⟩
  | col i => exact ⟨.inl (⟨0,by omega⟩,⟨i,ha⟩),by simp [inside]⟩
  | extra i => exact ⟨.inr ⟨i,ha⟩,by simp [inside]⟩
  | anchor => exact ⟨.inl (⟨0,by omega⟩,⟨0,by omega⟩),by simp [inside]⟩

theorem subset_block_iff {s r : ℕ} (hs : 3 ≤ s) {a b : Base}
    (ha : valid s r a) (hb : valid s r b) :
    block (s:=s) (r:=r) a ⊆ block b ↔ bLE a b := by
  constructor
  · intro h
    cases a with
    | row i =>
      cases b with
      | row j =>
        have q := h (show Sum.inl (⟨i,ha⟩,⟨0,by omega⟩) ∈ block (.row i) by simp [inside])
        simp [inside] at q
        simp [bLE,q]
      | col j =>
        obtain ⟨y,hy⟩ := notval hs j
        have q := h (show Sum.inl (⟨i,ha⟩,y) ∈ block (.row i) by simp [inside])
        exact False.elim (hy (by simpa [inside] using q))
      | extra j =>
        have q := h (show Sum.inl (⟨i,ha⟩,⟨0,by omega⟩) ∈ block (.row i) by simp [inside])
        simp [inside] at q
      | anchor =>
        obtain ⟨y,hy⟩ := notval hs 0
        have q := h (show Sum.inl (⟨i,ha⟩,y) ∈ block (.row i) by simp [inside])
        simp [inside,hy] at q
    | col i =>
      cases b with
      | row j =>
        obtain ⟨x,hx⟩ := notval hs j
        have q := h (show Sum.inl (x,⟨i,ha⟩) ∈ block (.col i) by simp [inside])
        exact False.elim (hx (by simpa [inside] using q))
      | col j =>
        have q := h (show Sum.inl (⟨0,by omega⟩,⟨i,ha⟩) ∈ block (.col i) by simp [inside])
        simp [inside] at q
        simp [bLE,q]
      | extra j =>
        have q := h (show Sum.inl (⟨0,by omega⟩,⟨i,ha⟩) ∈ block (.col i) by simp [inside])
        simp [inside] at q
      | anchor =>
        obtain ⟨x,hx⟩ := notval hs 0
        have q := h (show Sum.inl (x,⟨i,ha⟩) ∈ block (.col i) by simp [inside])
        simp [inside,hx] at q
    | extra i =>
      cases b with
      | row j =>
        have q := h (show Sum.inr ⟨i,ha⟩ ∈ block (.extra i) by simp [inside])
        simp [inside] at q
      | col j =>
        have q := h (show Sum.inr ⟨i,ha⟩ ∈ block (.extra i) by simp [inside])
        simp [inside] at q
      | extra j =>
        have q := h (show Sum.inr ⟨i,ha⟩ ∈ block (.extra i) by simp [inside])
        simp [inside] at q
        simp [bLE,q]
      | anchor =>
        have q := h (show Sum.inr ⟨i,ha⟩ ∈ block (.extra i) by simp [inside])
        simp [inside] at q
    | anchor =>
      cases b with
      | row j =>
        have q := h (show Sum.inl (⟨0,by omega⟩,⟨0,by omega⟩) ∈ block .anchor by simp [inside])
        simp [inside] at q
        simp [bLE,q.symm]
      | col j =>
        have q := h (show Sum.inl (⟨0,by omega⟩,⟨0,by omega⟩) ∈ block .anchor by simp [inside])
        simp [inside] at q
        simp [bLE,q.symm]
      | extra j =>
        have q := h (show Sum.inl (⟨0,by omega⟩,⟨0,by omega⟩) ∈ block .anchor by simp [inside])
        simp [inside] at q
      | anchor => simp [bLE]
  · intro h
    rcases h with rfl|⟨rfl,h⟩
    · exact Finset.Subset.refl _
    · rcases h with rfl|rfl <;> intro x hx <;> cases x <;> simp_all [inside]

theorem low_high_iff {s r : ℕ} (hs : 3 ≤ s) {a b : Base}
    (ha : valid s r a) (hb : valid s r b) :
    block (s:=s) (r:=r) a ⊆ (block b)ᶜ ↔ disj a b := by
  constructor
  · intro h
    cases a with
    | row i =>
      cases b with
      | row j =>
        intro e; subst j
        obtain ⟨x,hx⟩ := block_nonempty hs ha (r:=r)
        exact (Finset.mem_compl.mp (h hx)) hx
      | col j =>
        let x : Ground s r := .inl (⟨i,ha⟩,⟨j,hb⟩)
        exact False.elim ((Finset.mem_compl.mp (h (show x ∈ block (.row i) from by simp [x,inside]))) (by simp [x,inside]))
      | extra j => trivial
      | anchor =>
        intro e;subst i
        let x : Ground s r := .inl (⟨0,by omega⟩,⟨0,by omega⟩)
        exact (Finset.mem_compl.mp (h (show x ∈ block (.row 0) from by simp [x,inside]))) (by simp [x,inside])
    | col i =>
      cases b with
      | row j =>
        let x : Ground s r := .inl (⟨j,hb⟩,⟨i,ha⟩)
        exact False.elim ((Finset.mem_compl.mp (h (show x ∈ block (.col i) from by simp [x,inside]))) (by simp [x,inside]))
      | col j =>
        intro e;subst j
        obtain ⟨x,hx⟩ := block_nonempty hs ha (r:=r)
        exact (Finset.mem_compl.mp (h hx)) hx
      | extra j => trivial
      | anchor =>
        intro e;subst i
        let x : Ground s r := .inl (⟨0,by omega⟩,⟨0,by omega⟩)
        exact (Finset.mem_compl.mp (h (show x ∈ block (.col 0) from by simp [x,inside]))) (by simp [x,inside])
    | extra i =>
      cases b with
      | row j => trivial
      | col j => trivial
      | extra j =>
        intro e;subst j
        obtain ⟨x,hx⟩ := block_nonempty hs ha (r:=r)
        exact (Finset.mem_compl.mp (h hx)) hx
      | anchor => trivial
    | anchor =>
      cases b with
      | row j =>
        intro e;subst j
        let x : Ground s r := .inl (⟨0,by omega⟩,⟨0,by omega⟩)
        exact (Finset.mem_compl.mp (h (show x ∈ block .anchor from by simp [x,inside]))) (by simp [x,inside])
      | col j =>
        intro e;subst j
        let x : Ground s r := .inl (⟨0,by omega⟩,⟨0,by omega⟩)
        exact (Finset.mem_compl.mp (h (show x ∈ block .anchor from by simp [x,inside]))) (by simp [x,inside])
      | extra j => trivial
      | anchor =>
        obtain ⟨x,hx⟩ := block_nonempty hs ha (r:=r)
        exact (Finset.mem_compl.mp (h hx)) hx
  · intro h x hx
    apply Finset.mem_compl.mpr
    intro hy
    rcases x with ⟨x,y⟩ | x <;> cases a <;> cases b <;> simp_all [disj,inside]

theorem compl_subset_block_false {s r : ℕ} (hs : 3 ≤ s) {a b : Base}
    (ha : valid s r a) (hb : valid s r b) :
    ¬ (block (s:=s) (r:=r) a)ᶜ ⊆ block b := by
  intro h
  -- Pick a grid point outside both blocks.
  have choose2 : ∀ i j : ℕ, ∃ x : Fin s, x.val ≠ i ∧ x.val ≠ j := by
    intro i j
    by_cases h0 : 0 ≠ i ∧ 0 ≠ j
    · exact ⟨⟨0,by omega⟩,h0⟩
    · by_cases h1 : 1 ≠ i ∧ 1 ≠ j
      · exact ⟨⟨1,by omega⟩,h1⟩
      · push Not at h0 h1
        refine ⟨⟨2,by omega⟩,?_⟩
        change 2 ≠ i ∧ 2 ≠ j
        constructor
        · intro e
          have ei : i=2 := e.symm
          subst i
          have j0 := h0 (by decide)
          have j1 := h1 (by decide)
          omega
        · intro e
          have ej : j=2 := e.symm
          subst j
          by_cases hi0 : i=0
          · subst i
            exact (by decide : 1 ≠ 2) (h1 (by decide))
          · exact (by decide : 0 ≠ 2) (h0 (Ne.symm hi0))
  let i := match a with | .row i => i | .anchor => 0 | _ => 0
  let j := match b with | .row i => i | .anchor => 0 | _ => 0
  let k := match a with | .col i => i | .anchor => 0 | _ => 0
  let l := match b with | .col i => i | .anchor => 0 | _ => 0
  obtain ⟨x,hxi,hxj⟩ := choose2 i j
  obtain ⟨y,hyk,hyl⟩ := choose2 k l
  have hx : Sum.inl (x,y) ∉ block (r:=r) a := by
    cases a <;> simp_all [i,k,inside]
  have hy : Sum.inl (x,y) ∉ block (r:=r) b := by
    cases b <;> simp_all [j,l,inside]
  exact hy (h (Finset.mem_compl.mpr hx))

theorem real_iff {s r : ℕ} (hs : 3 ≤ s) {a b : Model}
    (ha : valid s r a.1) (hb : valid s r b.1) :
    real (s:=s) (r:=r) a ⊆ real b ↔ mLE a b := by
  rcases a with ⟨a,sa⟩; rcases b with ⟨b,sb⟩
  cases sa <;> cases sb
  · exact subset_block_iff hs ha hb
  · exact low_high_iff hs ha hb
  · exact iff_false_intro (compl_subset_block_false hs ha hb)
  · rw [real_hi,real_hi,Finset.compl_subset_compl]
    exact subset_block_iff hs hb ha

theorem mLE_antisymm {a b : Model} (h : mLE a b) (h' : mLE b a) : a=b := by
  rcases a with ⟨a,sa⟩; rcases b with ⟨b,sb⟩
  cases sa <;> cases sb <;> simp [mLE,bLE] at h h'
  · rcases h with rfl|h
    · rfl
    · rcases h' with e|e
      · exact congrArg (fun z => (z,false)) e.symm
      · have ea := h.1; subst a; rcases h.2 with e'|e' <;> simp_all
  · rcases h with rfl|h
    · rfl
    · rcases h' with e|e
      · exact congrArg (fun z => (z,true)) e
      · have eb := h.1; subst b; rcases h.2 with e'|e' <;> simp_all

theorem real_inj {s r : ℕ} (hs : 3 ≤ s) {a b : Model}
    (ha : valid s r a.1) (hb : valid s r b.1)
    (h : real (s:=s) (r:=r) a = real b) : a=b :=
  mLE_antisymm ((real_iff hs ha hb).mp (by rw [h]))
    ((real_iff hs hb ha).mp (by rw [h]))

def allBase (s r : ℕ) : Finset Base :=
  ((Finset.range s).image Base.row) ∪ ((Finset.range s).image Base.col) ∪
  ((Finset.range r).image Base.extra) ∪ {Base.anchor}

@[simp] theorem mem_allBase {s r : ℕ} {a : Base} : a ∈ allBase s r ↔ valid s r a := by
  cases a <;> simp [allBase,valid]

def fam (s r : ℕ) : Fam (Ground s r) :=
  ((allBase s r).product (Finset.univ : Finset Bool)).image real

theorem mem_fam_iff {s r : ℕ} {X : Finset (Ground s r)} :
    X ∈ fam s r ↔ ∃ a : Model, valid s r a.1 ∧ real a = X := by
  simp [fam, Finset.mem_image]

theorem fam_embeds {s r : ℕ} (hs : 3 ≤ s) : embeds (fam s r) := by
  classical
  choose f hf hreal using fun X : ↥(fam s r) => mem_fam_iff.mp X.2
  refine ⟨f,?_,?_⟩
  · intro a b h
    apply Subtype.ext
    exact (hreal a).symm.trans ((congrArg real h).trans (hreal b))
  · intro a b
    rw [←hreal a,←hreal b]
    exact real_iff hs (hf a) (hf b)

theorem fam_card_le (s r : ℕ) : (fam s r).card ≤ 4*s+2*r+2 := by
  have h1 := Finset.card_union_le ((Finset.range s).image Base.row) ((Finset.range s).image Base.col)
  have h2 := Finset.card_union_le (((Finset.range s).image Base.row) ∪ ((Finset.range s).image Base.col)) ((Finset.range r).image Base.extra)
  have h3 := Finset.card_union_le ((((Finset.range s).image Base.row) ∪ ((Finset.range s).image Base.col)) ∪ ((Finset.range r).image Base.extra)) {Base.anchor}
  have ha := Finset.card_image_le (s:=Finset.range s) (f:=Base.row)
  have hb := Finset.card_image_le (s:=Finset.range s) (f:=Base.col)
  have hc := Finset.card_image_le (s:=Finset.range r) (f:=Base.extra)
  have hbase : (allBase s r).card ≤ 2*s+r+1 := by
    simp [Finset.card_range] at ha hb hc
    simp only [Finset.card_singleton] at h3
    unfold allBase
    omega
  calc
    (fam s r).card ≤ ((allBase s r).product (Finset.univ : Finset Bool)).card :=
      Finset.card_image_le
    _ = (allBase s r).card * 2 := by simp
    _ ≤ 4*s+2*r+2 := by omega

end SatSquare
