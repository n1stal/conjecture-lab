module
public import Rigidity
@[expose] public section
namespace SatSquare

theorem gridHitR {s r : ℕ} {X : Finset (Ground s r)} (sel : Selection X)
    {Y : Finset (Ground s r)} (hy : Y=X ∨ Y=Xᶜ)
    (hg : ∃ z : Fin s × Fin s, Sum.inl z ∈ Y) :
    ∃ i : ℕ, Base.row i∈sel.S ∧ ¬ Y ⊆ (block (.row i))ᶜ := by
  obtain ⟨⟨i,j⟩,hz⟩ := hg
  have hex : ∃ b ∈ Y.image rtag, axis b≠.extra :=
    ⟨.row i.val,Finset.mem_image.mpr ⟨.inl (i,j),hz,rfl⟩,by simp [axis]⟩
  obtain ⟨b,hb,hbi,hax⟩ := sel.gridR Y hy hex
  obtain ⟨w,hw,he⟩ := Finset.mem_image.mp hbi
  subst b
  rcases w with ⟨u,v⟩|w
  · refine ⟨u.val,hb,?_⟩
    intro h
    exact (Finset.mem_compl.mp (h hw)) (by simp [inside])
  · simp [rtag,axis] at hax

theorem gridHitC {s r : ℕ} {X : Finset (Ground s r)} (sel : Selection X)
    {Y : Finset (Ground s r)} (hy : Y=X ∨ Y=Xᶜ)
    (hg : ∃ z : Fin s × Fin s, Sum.inl z ∈ Y) :
    ∃ i : ℕ, Base.col i∈sel.S ∧ ¬ Y ⊆ (block (.col i))ᶜ := by
  obtain ⟨⟨i,j⟩,hz⟩ := hg
  have hex : ∃ b ∈ Y.image ctag, axis b≠.extra :=
    ⟨.col j.val,Finset.mem_image.mpr ⟨.inl (i,j),hz,rfl⟩,by simp [axis]⟩
  obtain ⟨b,hb,hbi,hax⟩ := sel.gridC Y hy hex
  obtain ⟨w,hw,he⟩ := Finset.mem_image.mp hbi
  subst b
  rcases w with ⟨u,v⟩|w
  · refine ⟨v.val,hb,?_⟩
    intro h
    exact (Finset.mem_compl.mp (h hw)) (by simp [inside])
  · simp [ctag,axis] at hax

theorem no_grid_subset_row {s r : ℕ} {Y : Finset (Ground s r)}
    (h : ¬ ∃ z : Fin s × Fin s, Sum.inl z ∈ Y) (i : ℕ) :
    Y ⊆ (block (.row i))ᶜ := by
  intro x hx
  rcases x with z|z
  · exact False.elim (h ⟨z,hx⟩)
  · simp [inside]

theorem no_grid_subset_col {s r : ℕ} {Y : Finset (Ground s r)}
    (h : ¬ ∃ z : Fin s × Fin s, Sum.inl z ∈ Y) (i : ℕ) :
    Y ⊆ (block (.col i))ᶜ := by
  intro x hx
  rcases x with z|z
  · exact False.elim (h ⟨z,hx⟩)
  · simp [inside]

theorem low_impossible {s r : ℕ} {X : Finset (Ground s r)}
    (sel : Selection X) {Y : Finset (Ground s r)} (hy : Y=X ∨ Y=Xᶜ)
    {g : Model→Model} (eg : EmbOn sel.S g)
    (u : Model) (hu : u.2=false)
    (hsep : ∀ a : Model, a.1∈sel.S → u≠g a)
    (hdown : ∀ a : Model, a.1∈sel.S → (Y ⊆ real a ↔ mLE u (g a))) :
    False := by
  obtain ⟨rig⟩ := rigidity sel.hbasic eg
  have hp : Base.anchor∈sel.S := sel.hbasic basic_anchor
  have una : u.1≠.anchor := by
    intro eq
    have he : u=mp := Prod.ext eq hu
    exact hsep mp hp (he.trans rig.anchorLo.symm)
  have pair_ne : ∀ a∈sel.S, a≠.anchor → u.1 ≠ (g (hi a)).1 := by
    intro a ha hna he
    have eq : u=g (lo a) := Prod.ext (he.trans (rig.paired a ha hna).symm) (hu.trans (rig.sides a ha).1.symm)
    exact hsep (lo a) ha eq
  have hrelHi : ∀ a∈sel.S, (Y ⊆ (block a)ᶜ ↔ disj u.1 (g (hi a)).1) := by
    intro a ha
    simpa [mLE,hu,(rig.sides a ha).2] using hdown (hi a) ha
  have allaxis : axis u.1=rig.rowAxis ∨ axis u.1=rig.colAxis ∨ axis u.1=.extra := by
    have hna : axis u.1≠.anchor := fun h => una (axis_anchor.mp h)
    have hrn := rig.rowNE
    have hcn := rig.colNE
    have hrc := rig.axisNE
    have hra := rig.rowNA
    have hca := rig.colNA
    cases hr : rig.rowAxis <;> cases hc : rig.colAxis <;> cases h : axis u.1 <;> simp_all
  rcases allaxis with hrow|hcol|hext
  · by_cases hg : ∃ z : Fin s × Fin s, Sum.inl z ∈ Y
    · obtain ⟨i,hiS,hn⟩ := gridHitR sel hy hg
      apply hn
      apply (hrelHi _ hiS).mpr
      apply (disj_same una (rig.nonanchor _ hiS (by simp)).2 (hrow.trans (rig.rows i hiS).2.symm)).mpr
      exact pair_ne _ hiS (by simp)
    · let a := Base.col 0
      have ha : a∈sel.S := sel.hbasic (basic_col (by decide))
      have hsub := no_grid_subset_col hg 0
      have hd := (hrelHi a ha).mp hsub
      have hdiff : axis u.1 ≠ axis (g (hi a)).1 := by
        rw [hrow,(rig.cols 0 ha).2]
        exact rig.axisNE
      rcases (disj_diff una (rig.nonanchor _ ha (by simp [a])).2 hdiff).mp hd with h|h
      · exact rig.rowNE (hrow.symm.trans h)
      · exact rig.colNE ((rig.cols 0 ha).2.symm.trans h)
  · by_cases hg : ∃ z : Fin s × Fin s, Sum.inl z ∈ Y
    · obtain ⟨i,hiS,hn⟩ := gridHitC sel hy hg
      apply hn
      apply (hrelHi _ hiS).mpr
      apply (disj_same una (rig.nonanchor _ hiS (by simp)).2 (hcol.trans (rig.cols i hiS).2.symm)).mpr
      exact pair_ne _ hiS (by simp)
    · let a := Base.row 0
      have ha : a∈sel.S := sel.hbasic (basic_row (by decide))
      have hsub := no_grid_subset_row hg 0
      have hd := (hrelHi a ha).mp hsub
      have hdiff : axis u.1 ≠ axis (g (hi a)).1 := by
        rw [hcol,(rig.rows 0 ha).2]
        exact rig.axisNE.symm
      rcases (disj_diff una (rig.nonanchor _ ha (by simp [a])).2 hdiff).mp hd with h|h
      · exact rig.colNE (hcol.symm.trans h)
      · exact rig.rowNE ((rig.rows 0 ha).2.symm.trans h)
  · by_cases hn : Y.Nonempty
    · obtain ⟨b,hb,hbi⟩ := sel.hitR Y hy hn
      obtain ⟨w,hw,he⟩ := Finset.mem_image.mp hbi
      have hbp : rowPart b := he ▸ rtag_part w
      have hbna : b≠.anchor := by intro q;rw [q] at hbp;exact hbp
      have hsub := (hrelHi b hb).mpr
        (disj_extra_left hext (rig.nonanchor b hb hbna).2 (pair_ne b hb hbna))
      exact (Finset.mem_compl.mp (hsub hw)) ((mem_rtag w hbp).mpr he)
    · have he : Y=∅ := Finset.not_nonempty_iff_eq_empty.mp hn
      have h := (hdown mp hp).mp (by simp [he])
      rw [rig.anchorLo] at h
      have hh : bLE u.1 .anchor := by simpa [mLE,mp,hu] using h
      exact hh.elim una (fun q => una q.1)

def flip (a : Model) : Model := (a.1,!a.2)

@[simp] theorem flip_flip (a : Model) : flip (flip a)=a := by
  rcases a with ⟨a,sa⟩
  cases sa <;> rfl

theorem flip_inj : Function.Injective flip := fun _ _ h => by
  have hh := congrArg flip h
  simpa using hh

theorem mLE_flip (a b : Model) : mLE (flip a) (flip b) ↔ mLE b a := by
  rcases a with ⟨a,sa⟩;rcases b with ⟨b,sb⟩
  cases sa <;> cases sb <;> simp [flip,mLE,disj_symm]

theorem real_flip {s r : ℕ} (a : Model) : real (s:=s) (r:=r) (flip a)=(real a)ᶜ := by
  rcases a with ⟨a,sa⟩
  cases sa <;> simp [flip]

theorem no_extension {s r : ℕ} {X : Finset (Ground s r)}
    (sel : Selection X) {g : Model→Model} (eg : EmbOn sel.S g) (u : Model)
    (hsep : ∀ a : Model, a.1∈sel.S → u≠g a)
    (hdown : ∀ a : Model, a.1∈sel.S → (X ⊆ real a ↔ mLE u (g a)))
    (hup : ∀ a : Model, a.1∈sel.S → (real a ⊆ X ↔ mLE (g a) u)) : False := by
  by_cases h : u.2=false
  · exact low_impossible sel (Or.inl rfl) eg u h hsep hdown
  · have hu : u.2=true := by cases he : u.2 <;> simp_all
    let g' : Model→Model := fun a => flip (g (flip a))
    have eg' : EmbOn sel.S g' := by
      constructor
      · intro a b ha hb he
        apply flip_inj
        apply eg.inj (flip a) (flip b) ha hb
        exact flip_inj he
      · intro a b ha hb
        have h1 := eg.rel (flip b) (flip a) hb ha
        exact (mLE_flip b a).symm.trans (h1.trans (mLE_flip _ _).symm)
    have hsep' : ∀ a : Model, a.1∈sel.S → flip u≠g' a := by
      intro a ha he
      exact hsep (flip a) ha (flip_inj he)
    have hdown' : ∀ a : Model, a.1∈sel.S →
        (Xᶜ ⊆ real a ↔ mLE (flip u) (g' a)) := by
      intro a ha
      change Xᶜ ⊆ real a ↔ mLE (flip u) (flip (g (flip a)))
      rw [mLE_flip,←hup (flip a) ha,real_flip]
      simpa [Finset.compl_subset_compl] using
        (Finset.compl_subset_compl (s:=X) (t:=(real (s:=s) (r:=r) a)ᶜ))
    exact low_impossible sel (Or.inr rfl) eg' (flip u) (by simp [flip,hu]) hsep' hdown'

theorem sel_nonembed {s r : ℕ} (hs : 3≤s) {X : Finset (Ground s r)}
    (sel : Selection X) (hx : X∉fam s r) :
    ¬ embeds (insert X (subFam sel.S)) := by
  classical
  let H : Fam (Ground s r) := insert X (subFam sel.S)
  rintro ⟨f,hfi,hrel⟩
  let g : Model→Model := fun a =>
    if ha : a.1∈sel.S then f ⟨real a,Finset.mem_insert_of_mem (mem_subFam_iff.mpr ⟨a,ha,rfl⟩)⟩
    else mp
  let u := f (⟨X,Finset.mem_insert_self _ _⟩ : ↥H)
  have eqg : ∀ a : Model, ∀ ha : a.1∈sel.S,
      g a = f ⟨real a,Finset.mem_insert_of_mem (mem_subFam_iff.mpr ⟨a,ha,rfl⟩)⟩ := by
    intro a ha
    simp [g,ha]
  have eg : EmbOn sel.S g := by
    constructor
    · intro a b ha hb he
      rw [eqg a ha,eqg b hb] at he
      have h := congrArg (fun q : ↥H => q.1) (hfi he)
      exact real_inj hs (sel.hvalid a.1 ha) (sel.hvalid b.1 hb) h
    · intro a b ha hb
      rw [eqg a ha,eqg b hb]
      exact (real_iff hs (sel.hvalid a.1 ha) (sel.hvalid b.1 hb)).symm.trans (hrel
        ⟨real a,Finset.mem_insert_of_mem (mem_subFam_iff.mpr ⟨a,ha,rfl⟩)⟩
        ⟨real b,Finset.mem_insert_of_mem (mem_subFam_iff.mpr ⟨b,hb,rfl⟩)⟩)
  have hsep : ∀ a : Model, a.1∈sel.S → u≠g a := by
    intro a ha he
    rw [eqg a ha] at he
    have h := congrArg (fun q : ↥H => q.1) (hfi he)
    exact hx (mem_fam_iff.mpr ⟨a,sel.hvalid a.1 ha,h.symm⟩)
  have hdown : ∀ a : Model, a.1∈sel.S → (X ⊆ real a ↔ mLE u (g a)) := by
    intro a ha
    rw [eqg a ha]
    exact hrel ⟨X,Finset.mem_insert_self _ _⟩
      ⟨real a,Finset.mem_insert_of_mem (mem_subFam_iff.mpr ⟨a,ha,rfl⟩)⟩
  have hup : ∀ a : Model, a.1∈sel.S → (real a ⊆ X ↔ mLE (g a) u) := by
    intro a ha
    rw [eqg a ha]
    exact hrel ⟨real a,Finset.mem_insert_of_mem (mem_subFam_iff.mpr ⟨a,ha,rfl⟩)⟩
      ⟨X,Finset.mem_insert_self _ _⟩
  exact no_extension sel eg u hsep hdown hup

end SatSquare
