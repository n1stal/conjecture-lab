module
public import Select
@[expose] public section
namespace SatSquare

def differs {α : Type*} (A B C : Finset α) : Prop :=
  (cmp A C ∧ ¬ cmp B C) ∨ (¬ cmp A C ∧ cmp B C)
def between {α : Type*} (A B C : Finset α) : Prop :=
  (A ⊂ C ∧ C ⊂ B) ∨ (B ⊂ C ∧ C ⊂ A)

theorem cmp_symm {α : Type*} {A B : Finset α} : cmp A B ↔ cmp B A :=
  or_comm
theorem cmp_refl {α : Type*} (A : Finset α) : cmp A A := Or.inl (Finset.Subset.refl _)
theorem differs_symm {α : Type*} {A B C : Finset α} : differs A B C ↔ differs B A C := by
  unfold differs
  tauto
theorem differs_ne {α : Type*} {A B C : Finset α} (h : cmp A B) (hd : differs A B C) :
    C ≠ A ∧ C ≠ B := by
  constructor
  · rintro rfl
    exact hd.elim (fun q => q.2 (cmp_symm.mp h)) (fun q => q.1 (cmp_refl _))
  · rintro rfl
    exact hd.elim (fun q => q.2 (cmp_refl _)) (fun q => q.1 h)

theorem basic_anchor : Base.anchor ∈ basic := by decide
theorem basic_row {i : ℕ} (h : i≤2) : Base.row i ∈ basic := by
  have hh : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases hh with rfl|rfl|rfl <;> decide
theorem basic_col {i : ℕ} (h : i≤2) : Base.col i ∈ basic := by
  have hh : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases hh with rfl|rfl|rfl <;> decide

theorem basic_nonanchor_diff (a : Base) : ∃ b ∈ basic, b≠.anchor ∧ b≠a ∧ ¬ bLE .anchor b := by
  by_cases h : a=.row 1
  · exact ⟨.row 2,basic_row (by decide),by decide,by simp [h],by simp [bLE]⟩
  · exact ⟨.row 1,basic_row (by decide),by decide,Ne.symm h,by simp [bLE]⟩

theorem low_incomp_basic {s r : ℕ} (hs : 3≤s) {a : Base} (ha : valid s r a) :
    ∃ b ∈ basic, ¬ cmp (block (s:=s) (r:=r) a) (block b) := by
  obtain ⟨b,hb,hba,hne,hp⟩ := basic_nonanchor_diff a
  have hv := basic_valid hs b hb (r:=r)
  refine ⟨b,hb,?_⟩
  intro hc
  rcases hc with h|h
  · have := (subset_block_iff hs ha hv).mp h
    rcases this with e|⟨e,q⟩
    · exact hne e.symm
    · exact hp (Or.inr ⟨rfl,q⟩)
  · have := (subset_block_iff hs hv ha).mp h
    rcases this with e|e
    · exact hne e
    · exact hba e.1

theorem basic_disj_other (a b : Base) (hb : b≠.anchor) :
    ∃ c ∈ basic, c≠.anchor ∧ c≠a ∧ disj c b := by
  cases b with
  | anchor => contradiction
  | row i =>
    by_cases h0 : a=.row 0 ∨ i=0
    · by_cases h1 : a=.row 1 ∨ i=1
      · have h2 : a≠.row 2 ∧ 2≠i := by
          rcases h0 with h0|h0 <;> rcases h1 with h1|h1 <;> simp_all
        exact ⟨.row 2,basic_row (by decide),by decide,Ne.symm h2.1,h2.2⟩
      · push Not at h1
        exact ⟨.row 1,basic_row (by decide),by decide,Ne.symm h1.1,Ne.symm h1.2⟩
    · push Not at h0
      exact ⟨.row 0,basic_row (by decide),by decide,Ne.symm h0.1,Ne.symm h0.2⟩
  | col i =>
    by_cases h0 : a=.col 0 ∨ i=0
    · by_cases h1 : a=.col 1 ∨ i=1
      · have h2 : a≠.col 2 ∧ 2≠i := by
          rcases h0 with h0|h0 <;> rcases h1 with h1|h1 <;> simp_all
        exact ⟨.col 2,basic_col (by decide),by decide,Ne.symm h2.1,h2.2⟩
      · push Not at h1
        exact ⟨.col 1,basic_col (by decide),by decide,Ne.symm h1.1,Ne.symm h1.2⟩
    · push Not at h0
      exact ⟨.col 0,basic_col (by decide),by decide,Ne.symm h0.1,Ne.symm h0.2⟩
  | extra i =>
    by_cases h : a=.row 0
    · exact ⟨.row 1,basic_row (by decide),by decide,by simp [h],by trivial⟩
    · exact ⟨.row 0,basic_row (by decide),by decide,Ne.symm h,by trivial⟩

theorem anchor_intermediate {b : Base} (h : disj .anchor b) :
    ∃ c ∈ basic, c≠.anchor ∧ bLE .anchor c ∧ disj c b := by
  cases b with
  | anchor => exact False.elim h
  | row i => exact ⟨.row 0,basic_row (by decide),by decide,by simp [bLE],Ne.symm h⟩
  | col i => exact ⟨.col 0,basic_col (by decide),by decide,by simp [bLE],Ne.symm h⟩
  | extra i => exact ⟨.row 0,basic_row (by decide),by decide,by simp [bLE],by trivial⟩

theorem strict_real {s r : ℕ} (hs : 3≤s) {a b : Model}
    (ha : valid s r a.1) (hb : valid s r b.1) (hle : mLE a b) (hne : a≠b) :
    real (s:=s) (r:=r) a ⊂ real b :=
  Finset.ssubset_iff_subset_ne.mpr ⟨(real_iff hs ha hb).mpr hle,fun q => hne (real_inj hs ha hb q)⟩

def mcmp (a b : Model) : Prop := mLE a b ∨ mLE b a

theorem cmp_real_iff {s r : ℕ} (hs : 3≤s) {a b : Model}
    (ha : valid s r a.1) (hb : valid s r b.1) :
    cmp (real (s:=s) (r:=r) a) (real b) ↔ mcmp a b :=
  or_congr (real_iff hs ha hb) (real_iff hs hb ha)

theorem sel_uctp_old {s r : ℕ} (hs : 3≤s) {S : Finset Base}
    (hbasic : basic ⊆ S) (hv : ∀ a∈S, valid s r a) :
    uctp (subFam (s:=s) (r:=r) S) := by
  intro A hA B hB hAB hcover
  obtain ⟨a,ha,rfl⟩ := mem_subFam_iff.mp hA
  obtain ⟨b,hb,rfl⟩ := mem_subFam_iff.mp hB
  have va := hv a.1 ha
  have vb := hv b.1 hb
  have hab := (real_iff hs va vb).mp (Finset.ssubset_iff_subset_ne.mp hAB).1
  have hne : a≠b := fun e => (Finset.ssubset_iff_subset_ne.mp hAB).2 (congrArg real e)
  have hcAB : cmp (real (s:=s) (r:=r) a) (real b) := Or.inl (Finset.ssubset_iff_subset_ne.mp hAB).1
  have finish : ∀ c : Model, c.1∈S →
      ((mcmp a c ∧ ¬mcmp b c) ∨ (¬mcmp a c ∧ mcmp b c)) →
      ∃ C : Finset (Ground s r), C ∈ subFam S ∧ C≠real a ∧ C≠real b ∧ differs (real a) (real b) C := by
    intro c hc hd
    have h1 := cmp_real_iff hs va (hv c.1 hc)
    have h2 := cmp_real_iff hs vb (hv c.1 hc)
    have hD : differs (real (s:=s) (r:=r) a) (real b) (real c) := by
      unfold differs
      rw [h1,h2]
      exact hd
    exact ⟨real c,mem_subFam_iff.mpr ⟨c,hc,rfl⟩,(differs_ne hcAB hD).1,(differs_ne hcAB hD).2,hD⟩
  rcases a with ⟨a,sa⟩
  rcases b with ⟨b,sb⟩
  cases sa <;> cases sb
  · simp [mLE,bLE] at hab
    rcases hab with e|⟨e,eq⟩
    · exact False.elim (hne (by simp [e]))
    · subst a
      rcases eq with rfl|rfl
      · exact finish (.col 0,false) (hbasic (basic_col (by decide))) (by simp [mcmp,mLE,bLE])
      · exact finish (.row 0,false) (hbasic (basic_row (by decide))) (by simp [mcmp,mLE,bLE])
  · change disj a b at hab
    by_cases ea : a=.anchor
    · subst a
      obtain ⟨c,hc,hca,hac,hcb⟩ := anchor_intermediate hab
      apply False.elim
      apply hcover
      refine ⟨real (c,false),low_mem (hbasic hc),?_,?_⟩
      · exact strict_real hs (a:=(.anchor,false)) (b:=(c,false)) va (basic_valid hs c hc) hac (by simp [Ne.symm hca])
      · exact strict_real hs (a:=(c,false)) (b:=(b,true)) (basic_valid hs c hc) vb hcb (by simp)
    by_cases eb : b=.anchor
    · subst b
      obtain ⟨c,hc,hca,hbc,hca'⟩ := anchor_intermediate ((disj_symm _ _).mp hab)
      apply False.elim
      apply hcover
      refine ⟨real (c,true),high_mem (hbasic hc),?_,?_⟩
      · exact strict_real hs (a:=(a,false)) (b:=(c,true)) va (basic_valid hs c hc) ((disj_symm _ _).mp hca') (by simp)
      · exact strict_real hs (a:=(c,true)) (b:=(.anchor,true)) (basic_valid hs c hc) vb hbc (by simp [hca])
    obtain ⟨c,hc,hca,hne',hcb⟩ := basic_disj_other a b eb
    apply finish (c,false) (hbasic hc)
    simp [mcmp,mLE,bLE,ea,hca,hne',Ne.symm hne',hcb]
  · exact False.elim hab
  · simp [mLE,bLE] at hab
    rcases hab with e|⟨e,eq⟩
    · exact False.elim (hne (by simp [e]))
    · subst b
      rcases eq with rfl|rfl
      · exact finish (.col 0,true) (hbasic (basic_col (by decide))) (by simp [mcmp,mLE,bLE])
      · exact finish (.row 0,true) (hbasic (basic_row (by decide))) (by simp [mcmp,mLE,bLE])

theorem comp_mem_subFam {s r : ℕ} {S : Finset Base} {A : Finset (Ground s r)}
    (h : A ∈ subFam S) : Aᶜ ∈ subFam S := by
  obtain ⟨⟨a,sa⟩,ha,rfl⟩ := mem_subFam_iff.mp h
  cases sa
  · exact high_mem ha
  · simpa using low_mem (s:=s) (r:=r) ha

theorem comp_mem_fam {s r : ℕ} {A : Finset (Ground s r)}
    (h : A ∈ fam s r) : Aᶜ ∈ fam s r := by
  change A ∈ subFam (allBase s r) at h
  exact comp_mem_subFam h

theorem cmp_compl {α : Type*} [Fintype α] [DecidableEq α] (A B : Finset α) :
    cmp Aᶜ Bᶜ ↔ cmp A B := by
  simp only [cmp,Finset.compl_subset_compl]
  exact or_comm

theorem strict_compl {α : Type*} [Fintype α] [DecidableEq α] (A B : Finset α) :
    Aᶜ ⊂ Bᶜ ↔ B ⊂ A := by
  rw [Finset.ssubset_iff_subset_ne,Finset.ssubset_iff_subset_ne,Finset.compl_subset_compl]
  simp [ne_comm]

theorem between_compl {α : Type*} [Fintype α] [DecidableEq α] (A B C : Finset α) :
    between Aᶜ Bᶜ Cᶜ ↔ between A B C := by
  simp only [between,strict_compl]
  tauto

theorem differs_compl {α : Type*} [Fintype α] [DecidableEq α] (A B C : Finset α) :
    differs Aᶜ Bᶜ Cᶜ ↔ differs A B C := by
  simp only [differs,cmp_compl]

theorem elem_basic_singleton {s r : ℕ} (hs : 3≤s) {a : Base}
    (ha : valid s r a) (h : a=.anchor ∨ axis a=.extra) :
    ∃ x : Ground s r, block a = {x} := by
  rcases h with rfl|h
  · let x : Ground s r := .inl (⟨0,by omega⟩,⟨0,by omega⟩)
    refine ⟨x,?_⟩
    ext z
    rcases z with ⟨u,v⟩|z
    · simp [x,inside,Prod.ext_iff,Fin.ext_iff]
    · simp [x,inside]
  · cases a <;> simp [axis] at h
    rename_i i
    let x : Ground s r := .inr ⟨i,ha⟩
    refine ⟨x,?_⟩
    ext z
    rcases z with ⟨u,v⟩|z
    · simp [x,inside]
    · simp [x,inside,Fin.ext_iff]

theorem low_cover_new {s r : ℕ} (hs : 3≤s) {X : Finset (Ground s r)}
    (sel : Selection X) {Y : Finset (Ground s r)} (hy : Y=X ∨ Y=Xᶜ)
    (hout : Y ∉ fam s r) {a : Base} (ha : a∈sel.S)
    (hcomp : block a ⊂ Y ∨ Y ⊂ block a)
    (hnb : ∀ C ∈ subFam sel.S, ¬ between (block a) Y C) :
    ∃ C ∈ subFam sel.S, differs (block a) Y C := by
  have va := sel.hvalid a ha
  have outside : ∀ b ∈ sel.S, ∀ sb : Bool, Y ≠ real (b,sb) := by
    intro b hb sb e
    exact hout (mem_fam_iff.mpr ⟨(b,sb),sel.hvalid b hb,e.symm⟩)
  rcases hcomp with hbig|hsmall
  · -- Enlarge a lower block: a disjoint block hit by Y gives a top witness.
    have witness : ∃ C ∈ subFam sel.S, block a ⊂ C ∧ ¬ Y ⊆ C := by
      by_cases hx : a=.anchor
      · subst a
        have notboth : ¬ (Y ⊆ block (.row 0) ∧ Y ⊆ block (.col 0)) := by
          intro h
          apply (Finset.ssubset_iff_subset_ne.mp hbig).2
          apply Finset.Subset.antisymm (Finset.ssubset_iff_subset_ne.mp hbig).1
          intro z hz
          have h1 := h.1 hz
          have h2 := h.2 hz
          rcases z with ⟨u,v⟩|z <;> simp_all [inside]
        by_cases h : Y ⊆ block (.row 0)
        · refine ⟨block (.col 0),low_mem (sel.hbasic (basic_col (by decide))),?_,fun q => notboth ⟨h,q⟩⟩
          exact strict_real hs (a:=(.anchor,false)) (b:=(.col 0,false)) va (by simpa [valid] using (show 0<s by omega)) (by simp [mLE,bLE]) (by simp)
        · refine ⟨block (.row 0),low_mem (sel.hbasic (basic_row (by decide))),?_,h⟩
          exact strict_real hs (a:=(.anchor,false)) (b:=(.row 0,false)) va (by simpa [valid] using (show 0<s by omega)) (by simp [mLE,bLE]) (by simp)
      · have hmissing : ∃ z ∈ Y, z ∉ block a := by
          by_contra! h
          exact (Finset.ssubset_iff_subset_ne.mp hbig).2 (Finset.Subset.antisymm (Finset.ssubset_iff_subset_ne.mp hbig).1 h)
        obtain ⟨z,hz,hza⟩ := hmissing
        by_cases hp : rowPart a
        · obtain ⟨b,hb,hbi,hba⟩ := sel.diffR Y hy a ⟨rtag z,Finset.mem_image.mpr ⟨z,hz,rfl⟩,fun e => hza ((mem_rtag z hp).mpr e)⟩
          obtain ⟨w,hw,hew⟩ := Finset.mem_image.mp hbi
          have hbp : rowPart b := hew ▸ rtag_part w
          have hdisj := rowPart_disj hp hbp hba.symm
          refine ⟨(block b)ᶜ,high_mem hb,strict_real hs (a:=(a,false)) (b:=(b,true)) va (sel.hvalid b hb) hdisj (by simp),?_⟩
          intro h
          exact (Finset.mem_compl.mp (h hw)) ((mem_rtag w hbp).mpr hew)
        · have hp' : colPart a := by cases a <;> simp_all [rowPart,colPart]
          obtain ⟨b,hb,hbi,hba⟩ := sel.diffC Y hy a ⟨ctag z,Finset.mem_image.mpr ⟨z,hz,rfl⟩,fun e => hza ((mem_ctag z hp').mpr e)⟩
          obtain ⟨w,hw,hew⟩ := Finset.mem_image.mp hbi
          have hbp : colPart b := hew ▸ ctag_part w
          have hdisj := colPart_disj hp' hbp hba.symm
          refine ⟨(block b)ᶜ,high_mem hb,strict_real hs (a:=(a,false)) (b:=(b,true)) va (sel.hvalid b hb) hdisj (by simp),?_⟩
          intro h
          exact (Finset.mem_compl.mp (h hw)) ((mem_ctag w hbp).mpr hew)
    obtain ⟨C,hC,hAC,hYC⟩ := witness
    refine ⟨C,hC,Or.inl ⟨Or.inl (Finset.ssubset_iff_subset_ne.mp hAC).1,?_⟩⟩
    intro hh
    rcases hh with h|h
    · exact hYC h
    · have hne : C≠Y := fun e => hYC (by simp [e])
      exact hnb C hC (Or.inl ⟨hAC,Finset.ssubset_iff_subset_ne.mpr ⟨h,hne⟩⟩)
  · by_cases he : Y=∅
    · subst Y
      obtain ⟨b,hb,hinc⟩ := low_incomp_basic hs va
      exact ⟨block b,low_mem (sel.hbasic hb),Or.inr ⟨hinc,Or.inl (Finset.empty_subset _)⟩⟩
    have hne : Y.Nonempty := Finset.nonempty_iff_ne_empty.mpr he
    cases a with
    | row i =>
      obtain ⟨j,hj,hsub⟩ := sel.shrinkR Y hy i va hne hsmall
      refine ⟨(block (.col j))ᶜ,high_mem hj,Or.inr ⟨?_,Or.inl hsub⟩⟩
      intro h
      rcases h with h|h
      · have hh := (low_high_iff hs va (sel.hvalid _ hj)).mp h
        exact hh
      · exact compl_subset_block_false hs (sel.hvalid _ hj) va h
    | col i =>
      obtain ⟨j,hj,hsub⟩ := sel.shrinkC Y hy i va hne hsmall
      refine ⟨(block (.row j))ᶜ,high_mem hj,Or.inr ⟨?_,Or.inl hsub⟩⟩
      intro h
      rcases h with h|h
      · have hh := (low_high_iff hs va (sel.hvalid _ hj)).mp h
        exact hh
      · exact compl_subset_block_false hs (sel.hvalid _ hj) va h
    | extra i =>
      obtain ⟨x,hx⟩ := elem_basic_singleton hs va (Or.inr rfl)
      rw [hx] at hsmall
      have hcard := Finset.card_lt_card hsmall
      simp only [Finset.card_singleton] at hcard
      have hp := Finset.card_pos.mpr hne
      omega
    | anchor =>
      obtain ⟨x,hx⟩ := elem_basic_singleton hs va (Or.inl rfl)
      rw [hx] at hsmall
      have hcard := Finset.card_lt_card hsmall
      simp only [Finset.card_singleton] at hcard
      have hp := Finset.card_pos.mpr hne
      omega

theorem sel_uctp {s r : ℕ} (hs : 3≤s) {X : Finset (Ground s r)}
    (sel : Selection X) (hx : X ∉ fam s r) : uctp (insert X (subFam sel.S)) := by
  have old := sel_uctp_old hs sel.hbasic sel.hvalid
  have hXnot : X ∉ subFam sel.S := fun h => hx (subFam_subset sel.hvalid h)
  have localNew : ∀ A ∈ subFam sel.S, (A ⊂ X ∨ X ⊂ A) →
      (∀ C ∈ subFam sel.S, ¬ between A X C) →
      ∃ C ∈ subFam sel.S, differs A X C := by
    intro A hA hcomp hnb
    obtain ⟨⟨a,sa⟩,ha,rfl⟩ := mem_subFam_iff.mp hA
    cases sa
    · exact low_cover_new hs sel (Or.inl rfl) hx ha hcomp hnb
    · have hc : Xᶜ ∉ fam s r := fun h => hx (by simpa using comp_mem_fam h)
      have hcomp' : block (s:=s) (r:=r) a ⊂ Xᶜ ∨ Xᶜ ⊂ block a := by
        rcases hcomp with h|h
        · exact Or.inr (by simpa using (strict_compl X (block a)ᶜ).mpr h)
        · exact Or.inl (by simpa using (strict_compl (block a)ᶜ X).mpr h)
      have hnb' : ∀ C ∈ subFam sel.S, ¬ between (block a) Xᶜ C := by
        intro C hC h
        apply hnb Cᶜ (comp_mem_subFam hC)
        exact (between_compl (block a)ᶜ X Cᶜ).mp (by simpa using h)
      obtain ⟨C,hC,hD⟩ := low_cover_new hs sel (Or.inr rfl) hc ha hcomp' hnb'
      exact ⟨Cᶜ,comp_mem_subFam hC,(differs_compl (block a)ᶜ X Cᶜ).mp (by simpa using hD)⟩
  intro A hA B hB hAB hcover
  have hcmp : cmp A B := Or.inl (Finset.ssubset_iff_subset_ne.mp hAB).1
  have finish : ∀ C ∈ subFam sel.S, differs A B C →
      ∃ C ∈ insert X (subFam sel.S), C≠A ∧ C≠B ∧ differs A B C := by
    intro C hC hd
    exact ⟨C,Finset.mem_insert_of_mem hC,(differs_ne hcmp hd).1,(differs_ne hcmp hd).2,hd⟩
  rcases Finset.mem_insert.mp hA with ea|ha <;> rcases Finset.mem_insert.mp hB with eb|hb
  · subst A; subst B
    exact False.elim ((Finset.ssubset_iff_subset_ne.mp hAB).2 rfl)
  · subst A
    have hnb : ∀ C ∈ subFam sel.S, ¬ between B X C := by
      intro C hC h
      rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩
      · exact (Finset.ssubset_iff_subset_ne.mp hAB).2 (Finset.Subset.antisymm (Finset.ssubset_iff_subset_ne.mp hAB).1 ((Finset.ssubset_iff_subset_ne.mp h1).1.trans (Finset.ssubset_iff_subset_ne.mp h2).1))
      · exact hcover ⟨C,Finset.mem_insert_of_mem hC,h1,h2⟩
    obtain ⟨C,hC,hD⟩ := localNew B hb (Or.inr hAB) hnb
    exact finish C hC (differs_symm.mp hD)
  · subst B
    have hnb : ∀ C ∈ subFam sel.S, ¬ between A X C := by
      intro C hC h
      rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩
      · exact hcover ⟨C,Finset.mem_insert_of_mem hC,h1,h2⟩
      · exact (Finset.ssubset_iff_subset_ne.mp hAB).2 (Finset.Subset.antisymm (Finset.ssubset_iff_subset_ne.mp hAB).1 ((Finset.ssubset_iff_subset_ne.mp h1).1.trans (Finset.ssubset_iff_subset_ne.mp h2).1))
    obtain ⟨C,hC,hD⟩ := localNew A ha (Or.inl hAB) hnb
    exact finish C hC hD
  · obtain ⟨C,hC,hCA,hCB,hD⟩ := old A ha B hb hAB (fun ⟨C,hC,h1,h2⟩ => hcover ⟨C,Finset.mem_insert_of_mem hC,h1,h2⟩)
    exact finish C hC hD

end SatSquare
