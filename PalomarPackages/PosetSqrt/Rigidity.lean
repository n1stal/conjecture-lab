module
public import UCTP
@[expose] public section
namespace SatSquare
abbrev lo (a : Base) : Model := (a,false)
abbrev hi (a : Base) : Model := (a,true)

structure EmbOn (S : Finset Base) (g : Model → Model) : Prop where
  inj : ∀ a b : Model, a.1∈S → b.1∈S → g a=g b → a=b
  rel : ∀ a b : Model, a.1∈S → b.1∈S → (mLE a b ↔ mLE (g a) (g b))

theorem emb_anchors {S : Finset Base} (hs : basic⊆S) {g : Model→Model}
    (eg : EmbOn S g) : g mp=mp ∧ g mq=mq := by
  have h0 := hs (basic_row (i:=0) (by decide))
  have h1 := hs (basic_row (i:=1) (by decide))
  have h2 := hs (basic_row (i:=2) (by decide))
  have hp := hs basic_anchor
  have lep : mLE (g mp) (g (lo (.row 0))) :=
    (eg.rel mp _ hp h0).mp (by simp [mp,mLE,bLE])
  have le1 : mLE (g (lo (.row 0))) (g (hi (.row 1))) :=
    (eg.rel _ _ h0 h1).mp (by simp [mLE,disj])
  have le2 : mLE (g (lo (.row 0))) (g (hi (.row 2))) :=
    (eg.rel _ _ h0 h2).mp (by simp [mLE,disj])
  have hnep : g mp ≠ g (lo (.row 0)) := fun h => by
    have hh := eg.inj _ _ hp h0 h
    simp [mp] at hh
  have hne1 : g (lo (.row 0)) ≠ g (hi (.row 1)) := fun h => by
    have hh := eg.inj _ _ h0 h1 h
    simp at hh
  have hne2 : g (lo (.row 0)) ≠ g (hi (.row 2)) := fun h => by
    have hh := eg.inj _ _ h0 h2 h
    simp at hh
  have hp' : g mp=mp := by
    rcases chain3_anchor hnep hne1 lep le1 with e|e
    · exact e
    · rcases chain3_anchor hnep hne2 lep le2 with e'|e'
      · exact e'
      · have hh := eg.inj _ _ h1 h2 (e.trans e'.symm)
        simp at hh
  have leq : mLE (g (hi (.row 0))) (g mq) :=
    (eg.rel _ mq h0 hp).mp (by simp [mq,mLE,bLE])
  have le1' : mLE (g (lo (.row 1))) (g (hi (.row 0))) :=
    (eg.rel _ _ h1 h0).mp (by simp [mLE,disj])
  have le2' : mLE (g (lo (.row 2))) (g (hi (.row 0))) :=
    (eg.rel _ _ h2 h0).mp (by simp [mLE,disj])
  have hneq : g (hi (.row 0)) ≠ g mq := fun h => by
    have hh := eg.inj _ _ h0 hp h
    simp [mq] at hh
  have hne1' : g (lo (.row 1)) ≠ g (hi (.row 0)) := fun h => by
    have hh := eg.inj _ _ h1 h0 h
    simp at hh
  have hne2' : g (lo (.row 2)) ≠ g (hi (.row 0)) := fun h => by
    have hh := eg.inj _ _ h2 h0 h
    simp at hh
  refine ⟨hp',?_⟩
  rcases chain3_anchor hne1' hneq le1' leq with e|e
  · rcases chain3_anchor hne2' hneq le2' leq with e'|e'
    · have hh := eg.inj _ _ h1 h2 (e.trans e'.symm)
      simp at hh
    · exact e'
  · exact e

theorem emb_sides {S : Finset Base} (hs : basic⊆S) {g : Model→Model}
    (eg : EmbOn S g) :
    ∀ a∈S, (g (lo a)).2=false ∧ (g (hi a)).2=true := by
  obtain ⟨hp,hq⟩ := emb_anchors hs eg
  intro a ha
  by_cases h : a=.anchor
  · subst a
    exact ⟨congrArg Prod.snd hp,congrArg Prod.snd hq⟩
  obtain ⟨b,hb,hba,hne,hdb⟩ := basic_disj_other a a h
  have hbs := hs hb
  have hdb' := (disj_symm _ _).mp hdb
  have h1 := (eg.rel (lo a) (hi b) ha hbs).mp hdb'
  have h2 := (eg.rel (lo b) (hi a) hbs ha).mp hdb
  have ne1 : g (lo a)≠g (hi b) := fun q => by
    have hh := eg.inj _ _ ha hbs q
    simp at hh
  have ne2 : g (lo b)≠g (hi a) := fun q => by
    have hh := eg.inj _ _ hbs ha q
    simp at hh
  constructor
  · by_contra hfalse
    have htrue : (g (lo a)).2=true := by
      cases he : (g (lo a)).2 <;> simp_all
    have eq := upper_lt_target htrue ne1 h1
    have hh := eg.inj (hi b) mq hbs (hs basic_anchor) (eq.trans hq.symm)
    exact hba (congrArg Prod.fst hh)
  · by_contra hfalse
    have htrue : (g (hi a)).2=false := by
      cases he : (g (hi a)).2 <;> simp_all
    have eq := lower_gt_source htrue ne2 h2
    have hh := eg.inj (lo b) mp hbs (hs basic_anchor) (eq.trans hp.symm)
    exact hba (congrArg Prod.fst hh)

theorem emb_nonanchor {S : Finset Base} (hs : basic⊆S) {g : Model→Model}
    (eg : EmbOn S g) {a : Base} (ha : a∈S) (hna : a≠.anchor) :
    (g (lo a)).1 ≠ .anchor ∧ (g (hi a)).1 ≠ .anchor := by
  obtain ⟨hp,hq⟩ := emb_anchors hs eg
  obtain ⟨hl,hh⟩ := emb_sides hs eg a ha
  constructor
  · intro hb
    have eq : g (lo a)=mp := Prod.ext hb hl
    exact hna (congrArg Prod.fst (eg.inj (lo a) mp ha (hs basic_anchor) (eq.trans hp.symm)))
  · intro hb
    have eq : g (hi a)=mq := Prod.ext hb hh
    exact hna (congrArg Prod.fst (eg.inj (hi a) mq ha (hs basic_anchor) (eq.trans hq.symm)))

theorem emb_disj {S : Finset Base} (hs : basic⊆S) {g : Model→Model}
    (eg : EmbOn S g) {a b : Base} (ha : a∈S) (hb : b∈S) :
    disj a b ↔ disj (g (lo a)).1 (g (hi b)).1 := by
  have h := eg.rel (lo a) (hi b) ha hb
  simpa [mLE,(emb_sides hs eg a ha).1,(emb_sides hs eg b hb).2] using h

theorem notextra_lo {S : Finset Base} (hs : basic⊆S) {g : Model→Model}
    (eg : EmbOn S g) {a b c : Base} (ha : a∈S) (hb : b∈S) (hc : c∈S)
    (hbna : b≠.anchor) (hcna : c≠.anchor) (hbc : b≠c)
    (h1 : ¬disj a b) (h2 : ¬disj a c) :
    axis (g (lo a)).1 ≠ .extra := by
  intro h
  have eb : (g (lo a)).1 = (g (hi b)).1 := by
    by_contra hne
    exact h1 ((emb_disj hs eg ha hb).mpr (disj_extra_left h (emb_nonanchor hs eg hb hbna).2 hne))
  have ec : (g (lo a)).1 = (g (hi c)).1 := by
    by_contra hne
    exact h2 ((emb_disj hs eg ha hc).mpr (disj_extra_left h (emb_nonanchor hs eg hc hcna).2 hne))
  have eq : g (hi b)=g (hi c) := Prod.ext (eb.symm.trans ec)
    ((emb_sides hs eg b hb).2.trans (emb_sides hs eg c hc).2.symm)
  exact hbc (congrArg Prod.fst (eg.inj _ _ hb hc eq))

theorem notextra_hi {S : Finset Base} (hs : basic⊆S) {g : Model→Model}
    (eg : EmbOn S g) {a b c : Base} (ha : a∈S) (hb : b∈S) (hc : c∈S)
    (hbna : b≠.anchor) (hcna : c≠.anchor) (hbc : b≠c)
    (h1 : ¬disj b a) (h2 : ¬disj c a) :
    axis (g (hi a)).1 ≠ .extra := by
  intro h
  have eb : (g (lo b)).1 = (g (hi a)).1 := by
    by_contra hne
    exact h1 ((emb_disj hs eg hb ha).mpr (disj_extra_right (emb_nonanchor hs eg hb hbna).1 h hne))
  have ec : (g (lo c)).1 = (g (hi a)).1 := by
    by_contra hne
    exact h2 ((emb_disj hs eg hc ha).mpr (disj_extra_right (emb_nonanchor hs eg hc hcna).1 h hne))
  have eq : g (lo b)=g (lo c) := Prod.ext (eb.trans ec.symm)
    ((emb_sides hs eg b hb).1.trans (emb_sides hs eg c hc).1.symm)
  exact hbc (congrArg Prod.fst (eg.inj _ _ hb hc eq))

theorem notextra_row {S : Finset Base} (hs : basic⊆S) {g : Model→Model}
    (eg : EmbOn S g) {i : ℕ} (hiS : Base.row i∈S) :
    axis (g (lo (.row i))).1 ≠ .extra ∧ axis (g (hi (.row i))).1 ≠ .extra :=
  ⟨notextra_lo hs eg hiS (hs (basic_col (i:=0) (by decide))) (hs (basic_col (i:=1) (by decide)))
      (by decide) (by decide) (by decide) (by simp [disj]) (by simp [disj]),
   notextra_hi hs eg hiS (hs (basic_col (i:=0) (by decide))) (hs (basic_col (i:=1) (by decide)))
      (by decide) (by decide) (by decide) (by simp [disj]) (by simp [disj])⟩

theorem notextra_col {S : Finset Base} (hs : basic⊆S) {g : Model→Model}
    (eg : EmbOn S g) {i : ℕ} (hiS : Base.col i∈S) :
    axis (g (lo (.col i))).1 ≠ .extra ∧ axis (g (hi (.col i))).1 ≠ .extra :=
  ⟨notextra_lo hs eg hiS (hs (basic_row (i:=0) (by decide))) (hs (basic_row (i:=1) (by decide)))
      (by decide) (by decide) (by decide) (by simp [disj]) (by simp [disj]),
   notextra_hi hs eg hiS (hs (basic_row (i:=0) (by decide))) (hs (basic_row (i:=1) (by decide)))
      (by decide) (by decide) (by decide) (by simp [disj]) (by simp [disj])⟩

theorem same_of_disj_nonextra {a b : Base} (ha : a≠.anchor) (hb : b≠.anchor)
    (h1 : axis a≠.extra) (h2 : axis b≠.extra) (hd : disj a b) :
    axis a=axis b := by
  by_contra h
  exact ((disj_diff ha hb h).mp hd).elim h1 h2

theorem uniform_axis {S : Finset Base} (hs : basic⊆S) {g : Model→Model}
    (eg : EmbOn S g) (mk : ℕ→Base)
    (h0 : mk 0∈S) (h1 : mk 1∈S) (h2 : mk 2∈S)
    (hna : ∀ i, mk i≠.anchor)
    (hd : ∀ i j, i≠j → disj (mk i) (mk j))
    (hnex : ∀ i, mk i∈S → axis (g (lo (mk i))).1≠.extra ∧ axis (g (hi (mk i))).1≠.extra) :
    ∀ i, mk i∈S →
      axis (g (lo (mk i))).1 = axis (g (lo (mk 0))).1 ∧
      axis (g (hi (mk i))).1 = axis (g (lo (mk 0))).1 := by
  have pair : ∀ i j, mk i∈S → mk j∈S → i≠j →
      axis (g (lo (mk i))).1 = axis (g (hi (mk j))).1 := by
    intro i j hiS hjS hne
    exact same_of_disj_nonextra (emb_nonanchor hs eg hiS (hna i)).1
      (emb_nonanchor hs eg hjS (hna j)).2 (hnex i hiS).1 (hnex j hjS).2
      ((emb_disj hs eg hiS hjS).mp (hd i j hne))
  have low : ∀ i, mk i∈S → axis (g (lo (mk i))).1 = axis (g (lo (mk 0))).1 := by
    intro i hiS
    by_cases e : i=1
    · exact (pair i 2 hiS h2 (by omega)).trans (pair 0 2 h0 h2 (by decide)).symm
    · exact (pair i 1 hiS h1 e).trans (pair 0 1 h0 h1 (by decide)).symm
  intro i hiS
  refine ⟨low i hiS,?_⟩
  by_cases e : i=0
  · exact (pair 1 i h1 hiS (by omega)).symm.trans (low 1 h1)
  · exact (pair 0 i h0 hiS (Ne.symm e)).symm

structure Rigid (S : Finset Base) (g : Model→Model) where
  rowAxis : Axis
  colAxis : Axis
  rowNE : rowAxis ≠ .extra
  colNE : colAxis ≠ .extra
  axisNE : rowAxis ≠ colAxis
  rowNA : rowAxis ≠ .anchor
  colNA : colAxis ≠ .anchor
  anchorLo : g mp=mp
  anchorHi : g mq=mq
  sides : ∀ a∈S, (g (lo a)).2=false ∧ (g (hi a)).2=true
  nonanchor : ∀ a∈S, a≠.anchor → (g (lo a)).1≠.anchor ∧ (g (hi a)).1≠.anchor
  rows : ∀ i, Base.row i∈S → axis (g (lo (.row i))).1=rowAxis ∧ axis (g (hi (.row i))).1=rowAxis
  cols : ∀ i, Base.col i∈S → axis (g (lo (.col i))).1=colAxis ∧ axis (g (hi (.col i))).1=colAxis
  extras : ∀ i, Base.extra i∈S → axis (g (lo (.extra i))).1=.extra ∧ axis (g (hi (.extra i))).1=.extra
  paired : ∀ a∈S, a≠.anchor → (g (lo a)).1=(g (hi a)).1

theorem rigidity {S : Finset Base} (hs : basic⊆S) {g : Model→Model}
    (eg : EmbOn S g) : Nonempty (Rigid S g) := by
  let R := axis (g (lo (.row 0))).1
  let C := axis (g (lo (.col 0))).1
  have r0 := hs (basic_row (i:=0) (by decide))
  have r1 := hs (basic_row (i:=1) (by decide))
  have r2 := hs (basic_row (i:=2) (by decide))
  have c0 := hs (basic_col (i:=0) (by decide))
  have c1 := hs (basic_col (i:=1) (by decide))
  have c2 := hs (basic_col (i:=2) (by decide))
  have rows := uniform_axis hs eg Base.row r0 r1 r2 (fun _ => by simp)
    (fun i j h => h) (fun i h => notextra_row hs eg h)
  have cols := uniform_axis hs eg Base.col c0 c1 c2 (fun _ => by simp)
    (fun i j h => h) (fun i h => notextra_col hs eg h)
  have rn : R≠.extra := (notextra_row hs eg r0).1
  have cn : C≠.extra := (notextra_col hs eg c0).1
  have rna : R≠.anchor := fun q => (emb_nonanchor hs eg r0 (by decide)).1 (axis_anchor.mp q)
  have cna : C≠.anchor := fun q => (emb_nonanchor hs eg c0 (by decide)).1 (axis_anchor.mp q)
  have rcn : R≠C := by
    intro h
    have h0 : (g (lo (.row 0))).1 = (g (hi (.col 0))).1 := by
      by_contra hh
      have hd := (disj_same (emb_nonanchor hs eg r0 (by decide)).1
        (emb_nonanchor hs eg c0 (by decide)).2 (h.trans (cols 0 c0).2.symm)).mpr hh
      exact ((emb_disj hs eg r0 c0).mpr hd)
    have h1 : (g (lo (.row 0))).1 = (g (hi (.col 1))).1 := by
      by_contra hh
      have hd := (disj_same (emb_nonanchor hs eg r0 (by decide)).1
        (emb_nonanchor hs eg c1 (by decide)).2 (h.trans (cols 1 c1).2.symm)).mpr hh
      exact ((emb_disj hs eg r0 c1).mpr hd)
    have eq : g (hi (.col 0))=g (hi (.col 1)) := Prod.ext (h0.symm.trans h1)
      ((emb_sides hs eg _ c0).2.trans (emb_sides hs eg _ c1).2.symm)
    have hh := eg.inj _ _ c0 c1 eq
    simp at hh
  have extras : ∀ i, Base.extra i∈S → axis (g (lo (.extra i))).1=.extra ∧ axis (g (hi (.extra i))).1=.extra := by
    intro i hiS
    obtain ⟨hnaL,hnaH⟩ := emb_nonanchor hs eg hiS (by simp : Base.extra i≠.anchor)
    constructor
    · by_contra hn
      have hR := same_of_disj_nonextra hnaL (emb_nonanchor hs eg r0 (by decide)).2 hn
        (notextra_row hs eg r0).2 ((emb_disj hs eg hiS r0).mp (by trivial))
      have hC := same_of_disj_nonextra hnaL (emb_nonanchor hs eg c0 (by decide)).2 hn
        (notextra_col hs eg c0).2 ((emb_disj hs eg hiS c0).mp (by trivial))
      exact rcn (((rows 0 r0).2.symm.trans hR.symm).trans (hC.trans (cols 0 c0).2))
    · by_contra hn
      have hR := same_of_disj_nonextra (emb_nonanchor hs eg r0 (by decide)).1 hnaH rn hn
        ((emb_disj hs eg r0 hiS).mp (by trivial))
      have hC := same_of_disj_nonextra (emb_nonanchor hs eg c0 (by decide)).1 hnaH cn hn
        ((emb_disj hs eg c0 hiS).mp (by trivial))
      exact rcn (hR.trans hC.symm)
  refine ⟨⟨R,C,rn,cn,rcn,rna,cna,(emb_anchors hs eg).1,(emb_anchors hs eg).2,
    emb_sides hs eg,fun a ha h => emb_nonanchor hs eg ha h,rows,cols,extras,?_⟩⟩
  intro a ha hna
  have eq : axis (g (lo a)).1 = axis (g (hi a)).1 := by
    cases a with
    | row i => exact (rows i ha).1.trans (rows i ha).2.symm
    | col i => exact (cols i ha).1.trans (cols i ha).2.symm
    | extra i => exact (extras i ha).1.trans (extras i ha).2.symm
    | anchor => contradiction
  by_contra hne
  have hd := (disj_same (emb_nonanchor hs eg ha hna).1 (emb_nonanchor hs eg ha hna).2 eq).mpr hne
  have hh := (emb_disj hs eg ha ha).mpr hd
  cases a <;> simp [disj] at hh

end SatSquare
