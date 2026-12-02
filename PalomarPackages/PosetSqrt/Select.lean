module
public import Grid
@[expose] public section
namespace SatSquare
set_option maxHeartbeats 600000

def rtag {s r : ℕ} : Ground s r → Base
  | .inl (x,_) => .row x.val
  | .inr x => .extra x.val

def ctag {s r : ℕ} : Ground s r → Base
  | .inl (_,y) => .col y.val
  | .inr x => .extra x.val

def rowPart : Base → Prop
  | .row _ | .extra _ => True
  | _ => False

def colPart : Base → Prop
  | .col _ | .extra _ => True
  | _ => False

theorem rtag_valid {s r : ℕ} (x : Ground s r) : valid s r (rtag x) := by
  rcases x with ⟨x,y⟩|x <;> simp [rtag,valid]
theorem ctag_valid {s r : ℕ} (x : Ground s r) : valid s r (ctag x) := by
  rcases x with ⟨x,y⟩|x <;> simp [ctag,valid]

theorem rtag_part {s r : ℕ} (x : Ground s r) : rowPart (rtag x) := by
  rcases x with ⟨x,y⟩|x <;> trivial
theorem ctag_part {s r : ℕ} (x : Ground s r) : colPart (ctag x) := by
  rcases x with ⟨x,y⟩|x <;> trivial

theorem mem_rtag {s r : ℕ} (x : Ground s r) {b : Base} (hb : rowPart b) :
    x ∈ block b ↔ rtag x = b := by
  rcases x with ⟨x,y⟩|x <;> cases b <;> simp_all [rowPart,rtag,inside]

theorem mem_ctag {s r : ℕ} (x : Ground s r) {b : Base} (hb : colPart b) :
    x ∈ block b ↔ ctag x = b := by
  rcases x with ⟨x,y⟩|x <;> cases b <;> simp_all [colPart,ctag,inside]

theorem rowPart_disj {a b : Base} (ha : rowPart a) (hb : rowPart b) (hne : a≠b) : disj a b := by
  cases a <;> cases b <;> simp_all [rowPart,disj]
theorem colPart_disj {a b : Base} (ha : colPart a) (hb : colPart b) (hne : a≠b) : disj a b := by
  cases a <;> cases b <;> simp_all [colPart,disj]

theorem pick2 (T : Finset Base) :
    ∃ S ⊆ T, S.card ≤ 2 ∧
      (T.Nonempty → S.Nonempty) ∧
      (∀ a : Base, (∃ b ∈ T, b≠a) → ∃ b ∈ S, b≠a) ∧
      ((∃ b ∈ T, axis b ≠ .extra) → ∃ b ∈ S, axis b ≠ .extra) := by
  classical
  by_cases h : T.Nonempty
  · obtain ⟨x,hx,hpref⟩ : ∃ x ∈ T, ((∃ b ∈ T, axis b ≠ .extra) → axis x ≠ .extra) := by
      by_cases hq : ∃ b ∈ T, axis b ≠ .extra
      · obtain ⟨x,hx,ha⟩ := hq
        exact ⟨x,hx,fun _ => ha⟩
      · obtain ⟨x,hx⟩ := h
        exact ⟨x,hx,fun q => False.elim (hq q)⟩
    by_cases h' : ∃ y ∈ T, y≠x
    · obtain ⟨y,hy,hyx⟩ := h'
      refine ⟨{x,y},?_,?_,fun _ => ⟨x,by simp⟩,?_,fun h => ⟨x,by simp,hpref h⟩⟩
      · intro a ha
        simp at ha
        exact ha.elim (fun h => h ▸ hx) (fun h => h ▸ hy)
      · simp [Finset.card_insert_of_notMem,hyx.symm]
      · intro a _
        by_cases e : x=a
        · exact ⟨y,by simp,by simpa [e] using hyx⟩
        · exact ⟨x,by simp,e⟩
    · refine ⟨{x},?_,by simp,fun _ => ⟨x,by simp⟩,?_,fun h => ⟨x,by simp,hpref h⟩⟩
      · intro a ha
        simpa using (show a=x from Finset.mem_singleton.mp ha) ▸ hx
      · intro a ⟨b,hb,hba⟩
        have hbx : b=x := by
          by_contra hne
          exact h' ⟨b,hb,hne⟩
        exact ⟨x,by simp,by simpa [hbx] using hba⟩
  · exact ⟨∅,Finset.empty_subset _,by simp,fun e => False.elim (h e),fun a ⟨b,hb,_⟩ => False.elim (h ⟨b,hb⟩),fun ⟨b,hb,_⟩ => False.elim (h ⟨b,hb⟩)⟩

theorem row_shrink {s r : ℕ} (X : Finset (Ground s r)) :
    ∃ S : Finset Base, S.card ≤ 1 ∧ (∀ a ∈ S, valid s r a) ∧
      ∀ i : ℕ, i<s → X.Nonempty → X ⊂ block (.row i) →
        ∃ j : ℕ, .col j ∈ S ∧ X ⊆ (block (.col j))ᶜ := by
  classical
  by_cases hex : ∃ i : ℕ, i<s ∧ X.Nonempty ∧ X ⊂ block (.row i)
  · obtain ⟨i,hi,hne,hsub⟩ := hex
    have hmissing : ∃ z ∈ block (s:=s) (r:=r) (.row i), z ∉ X := by
      by_contra! h
      exact (Finset.ssubset_iff_subset_ne.mp hsub).2 (Finset.Subset.antisymm (Finset.ssubset_iff_subset_ne.mp hsub).1 h)
    obtain ⟨z,hz,hzx⟩ := hmissing
    rcases z with ⟨a,b⟩|a
    · have hai : a.val=i := by simpa [inside] using hz
      refine ⟨{Base.col b.val},by simp,?_,?_⟩
      · intro t ht
        have eq := Finset.mem_singleton.mp ht
        subst t
        exact b.isLt
      · intro k hk hx hsk
        obtain ⟨w,hw⟩ := hx
        have hwi := (mem_rtag w (by trivial : rowPart (.row i))).mp ((Finset.ssubset_iff_subset_ne.mp hsub).1 hw)
        have hwk := (mem_rtag w (by trivial : rowPart (.row k))).mp ((Finset.ssubset_iff_subset_ne.mp hsk).1 hw)
        have eq : i=k := by simpa using hwi.symm.trans hwk
        subst k
        refine ⟨b.val,by simp,?_⟩
        intro w hw
        apply Finset.mem_compl.mpr
        intro hwc
        have hwr := (Finset.ssubset_iff_subset_ne.mp hsub).1 hw
        rcases w with ⟨u,v⟩|u
        · simp [inside] at hwr hwc
          have eu : u=a := Fin.ext (hwr.trans hai.symm)
          have ev : v=b := Fin.ext hwc
          subst u;subst v
          exact hzx hw
        · simp [inside] at hwr
    · simp [inside] at hz
  · exact ⟨∅,by simp,by simp,fun i hi hne hsub => False.elim (hex ⟨i,hi,hne,hsub⟩)⟩

theorem col_shrink {s r : ℕ} (X : Finset (Ground s r)) :
    ∃ S : Finset Base, S.card ≤ 1 ∧ (∀ a ∈ S, valid s r a) ∧
      ∀ i : ℕ, i<s → X.Nonempty → X ⊂ block (.col i) →
        ∃ j : ℕ, .row j ∈ S ∧ X ⊆ (block (.row j))ᶜ := by
  classical
  by_cases hex : ∃ i : ℕ, i<s ∧ X.Nonempty ∧ X ⊂ block (.col i)
  · obtain ⟨i,hi,hne,hsub⟩ := hex
    have hmissing : ∃ z ∈ block (s:=s) (r:=r) (.col i), z ∉ X := by
      by_contra! h
      exact (Finset.ssubset_iff_subset_ne.mp hsub).2 (Finset.Subset.antisymm (Finset.ssubset_iff_subset_ne.mp hsub).1 h)
    obtain ⟨z,hz,hzx⟩ := hmissing
    rcases z with ⟨a,b⟩|a
    · have hbi : b.val=i := by simpa [inside] using hz
      refine ⟨{Base.row a.val},by simp,?_,?_⟩
      · intro t ht
        have eq := Finset.mem_singleton.mp ht
        subst t
        exact a.isLt
      · intro k hk hx hsk
        obtain ⟨w,hw⟩ := hx
        have hwi := (mem_ctag w (by trivial : colPart (.col i))).mp ((Finset.ssubset_iff_subset_ne.mp hsub).1 hw)
        have hwk := (mem_ctag w (by trivial : colPart (.col k))).mp ((Finset.ssubset_iff_subset_ne.mp hsk).1 hw)
        have eq : i=k := by simpa using hwi.symm.trans hwk
        subst k
        refine ⟨a.val,by simp,?_⟩
        intro w hw
        apply Finset.mem_compl.mpr
        intro hwr
        have hwc := (Finset.ssubset_iff_subset_ne.mp hsub).1 hw
        rcases w with ⟨u,v⟩|u
        · simp [inside] at hwr hwc
          have eu : u=a := Fin.ext hwr
          have ev : v=b := Fin.ext (hwc.trans hbi.symm)
          subst u;subst v
          exact hzx hw
        · simp [inside] at hwc
    · simp [inside] at hz
  · exact ⟨∅,by simp,by simp,fun i hi hne hsub => False.elim (hex ⟨i,hi,hne,hsub⟩)⟩

def basic : Finset Base := {.anchor, .row 0, .row 1, .row 2, .col 0, .col 1, .col 2}

theorem basic_card : basic.card ≤ 7 := by decide

theorem basic_valid {s r : ℕ} (hs : 3≤s) : ∀ b ∈ basic, valid s r b := by
  intro b hb
  simp [basic] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [valid] <;> omega

structure Selection {s r : ℕ} (X : Finset (Ground s r)) where
  S : Finset Base
  hbasic : basic ⊆ S
  hvalid : ∀ a ∈ S, valid s r a
  hcard : S.card ≤ 19
  hitR : ∀ Y : Finset (Ground s r), (Y=X ∨ Y=Xᶜ) → Y.Nonempty →
    ∃ b ∈ S, b ∈ Y.image rtag
  hitC : ∀ Y : Finset (Ground s r), (Y=X ∨ Y=Xᶜ) → Y.Nonempty →
    ∃ b ∈ S, b ∈ Y.image ctag
  diffR : ∀ Y : Finset (Ground s r), (Y=X ∨ Y=Xᶜ) →
    ∀ a : Base, (∃ b ∈ Y.image rtag, b≠a) →
      ∃ b ∈ S, b ∈ Y.image rtag ∧ b≠a
  diffC : ∀ Y : Finset (Ground s r), (Y=X ∨ Y=Xᶜ) →
    ∀ a : Base, (∃ b ∈ Y.image ctag, b≠a) →
      ∃ b ∈ S, b ∈ Y.image ctag ∧ b≠a
  gridR : ∀ Y : Finset (Ground s r), (Y=X ∨ Y=Xᶜ) →
    (∃ b ∈ Y.image rtag, axis b ≠ .extra) →
      ∃ b ∈ S, b ∈ Y.image rtag ∧ axis b ≠ .extra
  gridC : ∀ Y : Finset (Ground s r), (Y=X ∨ Y=Xᶜ) →
    (∃ b ∈ Y.image ctag, axis b ≠ .extra) →
      ∃ b ∈ S, b ∈ Y.image ctag ∧ axis b ≠ .extra
  shrinkR : ∀ Y : Finset (Ground s r), (Y=X ∨ Y=Xᶜ) →
    ∀ i, i<s → Y.Nonempty → Y ⊂ block (.row i) →
      ∃ j, .col j ∈ S ∧ Y ⊆ (block (.col j))ᶜ
  shrinkC : ∀ Y : Finset (Ground s r), (Y=X ∨ Y=Xᶜ) →
    ∀ i, i<s → Y.Nonempty → Y ⊂ block (.col i) →
      ∃ j, .row j ∈ S ∧ Y ⊆ (block (.row j))ᶜ

theorem selection_exists {s r : ℕ} (hs : 3≤s) (X : Finset (Ground s r)) :
    Nonempty (Selection X) := by
  classical
  obtain ⟨R,hR,hr,hrne,hrdiff,hrgrid⟩ := pick2 (X.image rtag)
  obtain ⟨C,hC,hc,hcne,hcdiff,hcgrid⟩ := pick2 (X.image ctag)
  obtain ⟨R',hR',hr',hrne',hrdiff',hrgrid'⟩ := pick2 (Xᶜ.image rtag)
  obtain ⟨C',hC',hc',hcne',hcdiff',hcgrid'⟩ := pick2 (Xᶜ.image ctag)
  obtain ⟨A,ha,hav,has⟩ := row_shrink X
  obtain ⟨B,hb,hbv,hbs⟩ := col_shrink X
  obtain ⟨A',ha',hav',has'⟩ := row_shrink Xᶜ
  obtain ⟨B',hb',hbv',hbs'⟩ := col_shrink Xᶜ
  let S := basic ∪ R ∪ C ∪ R' ∪ C' ∪ A ∪ B ∪ A' ∪ B'
  have rS : R ⊆ S := by intro a h; simp [S,h]
  have cS : C ⊆ S := by intro a h; simp [S,h]
  have rS' : R' ⊆ S := by intro a h; simp [S,h]
  have cS' : C' ⊆ S := by intro a h; simp [S,h]
  have aS : A ⊆ S := by intro a h; simp [S,h]
  have bS : B ⊆ S := by intro a h; simp [S,h]
  have aS' : A' ⊆ S := by intro a h; simp [S,h]
  have bS' : B' ⊆ S := by intro a h; simp [S,h]
  have tagR : ∀ {Y : Finset (Ground s r)} {a : Base}, a ∈ Y.image rtag → valid s r a := by
    intro Y a h
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp h
    exact rtag_valid x
  have tagC : ∀ {Y : Finset (Ground s r)} {a : Base}, a ∈ Y.image ctag → valid s r a := by
    intro Y a h
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp h
    exact ctag_valid x
  refine ⟨⟨S,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro a h; simp [S,h]
  · intro a haS
    simp only [S,Finset.mem_union] at haS
    rcases haS with h|h
    · rcases h with h|h
      · rcases h with h|h
        · rcases h with h|h
          · rcases h with h|h
            · rcases h with h|h
              · rcases h with h|h
                · rcases h with h|h
                  · exact basic_valid hs a h
                  · exact tagR (hR h)
                · exact tagC (hC h)
              · exact tagR (hR' h)
            · exact tagC (hC' h)
          · exact hav a h
        · exact hbv a h
      · exact hav' a h
    · exact hbv' a h
  · have h1 := Finset.card_union_le basic R
    have h2 := Finset.card_union_le (basic ∪ R) C
    have h3 := Finset.card_union_le (basic ∪ R ∪ C) R'
    have h4 := Finset.card_union_le (basic ∪ R ∪ C ∪ R') C'
    have h5 := Finset.card_union_le (basic ∪ R ∪ C ∪ R' ∪ C') A
    have h6 := Finset.card_union_le (basic ∪ R ∪ C ∪ R' ∪ C' ∪ A) B
    have h7 := Finset.card_union_le (basic ∪ R ∪ C ∪ R' ∪ C' ∪ A ∪ B) A'
    have h8 := Finset.card_union_le (basic ∪ R ∪ C ∪ R' ∪ C' ∪ A ∪ B ∪ A') B'
    have hh := basic_card
    dsimp [S]; omega
  · intro Y h hne
    rcases h with h|h <;> subst Y
    · obtain ⟨b,hb⟩ := hrne (hne.image rtag)
      exact ⟨b,rS hb,hR hb⟩
    · obtain ⟨b,hb⟩ := hrne' (hne.image rtag)
      exact ⟨b,rS' hb,hR' hb⟩
  · intro Y h hne
    rcases h with h|h <;> subst Y
    · obtain ⟨b,hb⟩ := hcne (hne.image ctag)
      exact ⟨b,cS hb,hC hb⟩
    · obtain ⟨b,hb⟩ := hcne' (hne.image ctag)
      exact ⟨b,cS' hb,hC' hb⟩
  · intro Y h a he
    rcases h with h|h <;> subst Y
    · obtain ⟨b,hb,hba⟩ := hrdiff a he
      exact ⟨b,rS hb,hR hb,hba⟩
    · obtain ⟨b,hb,hba⟩ := hrdiff' a he
      exact ⟨b,rS' hb,hR' hb,hba⟩
  · intro Y h a he
    rcases h with h|h <;> subst Y
    · obtain ⟨b,hb,hba⟩ := hcdiff a he
      exact ⟨b,cS hb,hC hb,hba⟩
    · obtain ⟨b,hb,hba⟩ := hcdiff' a he
      exact ⟨b,cS' hb,hC' hb,hba⟩
  · intro Y h he
    rcases h with h|h <;> subst Y
    · obtain ⟨b,hb,hbe⟩ := hrgrid he
      exact ⟨b,rS hb,hR hb,hbe⟩
    · obtain ⟨b,hb,hbe⟩ := hrgrid' he
      exact ⟨b,rS' hb,hR' hb,hbe⟩
  · intro Y h he
    rcases h with h|h <;> subst Y
    · obtain ⟨b,hb,hbe⟩ := hcgrid he
      exact ⟨b,cS hb,hC hb,hbe⟩
    · obtain ⟨b,hb,hbe⟩ := hcgrid' he
      exact ⟨b,cS' hb,hC' hb,hbe⟩
  · intro Y h i hi hn hs
    rcases h with h|h <;> subst Y
    · obtain ⟨j,hj,hsub⟩ := has i hi hn hs
      exact ⟨j,aS hj,hsub⟩
    · obtain ⟨j,hj,hsub⟩ := has' i hi hn hs
      exact ⟨j,aS' hj,hsub⟩
  · intro Y h i hi hn hs
    rcases h with h|h <;> subst Y
    · obtain ⟨j,hj,hsub⟩ := hbs i hi hn hs
      exact ⟨j,bS hj,hsub⟩
    · obtain ⟨j,hj,hsub⟩ := hbs' i hi hn hs
      exact ⟨j,bS' hj,hsub⟩

def subFam {s r : ℕ} (S : Finset Base) : Fam (Ground s r) :=
  (S.product (Finset.univ : Finset Bool)).image real

theorem mem_subFam_iff {s r : ℕ} {S : Finset Base} {X : Finset (Ground s r)} :
    X ∈ subFam S ↔ ∃ a : Model, a.1 ∈ S ∧ real a = X := by
  simp [subFam,Finset.mem_image]

theorem subFam_subset {s r : ℕ} {S : Finset Base} (h : ∀ a ∈ S, valid s r a) :
    subFam S ⊆ fam s r := by
  intro X hX
  obtain ⟨a,ha,rfl⟩ := mem_subFam_iff.mp hX
  exact mem_fam_iff.mpr ⟨a,h a.1 ha,rfl⟩

theorem subFam_card_le {s r : ℕ} (S : Finset Base) :
    (subFam (s:=s) (r:=r) S).card ≤ 2*S.card := by
  calc
    _ ≤ (S.product (Finset.univ : Finset Bool)).card := Finset.card_image_le
    _ = 2*S.card := by simp [Nat.mul_comm]

theorem low_mem {s r : ℕ} {S : Finset Base} {a : Base} (ha : a∈S) :
    block (s:=s) (r:=r) a ∈ subFam S :=
  mem_subFam_iff.mpr ⟨(a,false),ha,rfl⟩
theorem high_mem {s r : ℕ} {S : Finset Base} {a : Base} (ha : a∈S) :
    (block (s:=s) (r:=r) a)ᶜ ∈ subFam S :=
  mem_subFam_iff.mpr ⟨(a,true),ha,rfl⟩

end SatSquare
