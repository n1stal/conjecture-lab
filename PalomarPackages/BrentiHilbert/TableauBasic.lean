module
public import Mathlib.Combinatorics.Young.SemistandardTableau
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.WellFounded
public import HilbertCore

@[expose] public section
open Finset Polynomial
namespace BrentiHilbert

abbrev Cell (μ : YoungDiagram) := ↥μ.cells

abbrev Standard (μ : YoungDiagram) :=
  {r : Cell μ ≃ Fin μ.card // Monotone r}

theorem standard_finite (μ : YoungDiagram) : Finite (Standard μ) := inferInstance

noncomputable instance (μ : YoungDiagram) : Fintype (Standard μ) := @Fintype.ofFinite (Standard μ) (standard_finite μ)

abbrev Semistandard (μ : YoungDiagram) (q : ℕ) :=
  {f : Cell μ→Fin q //
    (∀ c d, c.val.1=d.val.1 → c.val.2≤d.val.2 → f c≤f d) ∧
    (∀ c d, c.val.2=d.val.2 → c.val.1<d.val.1 → f c<f d)}

noncomputable instance (μ : YoungDiagram) (q : ℕ) : Fintype (Semistandard μ q) :=
  Fintype.ofFinite _

def rowAt (μ : YoungDiagram) (T : Standard μ) (i : Fin μ.card) : ℕ :=
  (T.val.symm i).val.1

def colAt (μ : YoungDiagram) (T : Standard μ) (i : Fin μ.card) : ℕ :=
  (T.val.symm i).val.2

theorem nextIdx_bound (μ : YoungDiagram) (i : Fin (μ.card-1)) : i.val+1 < μ.card := Nat.lt_sub_iff_add_lt.mp i.isLt

def nextIdx (μ : YoungDiagram) (i : Fin (μ.card-1)) : Fin μ.card :=
  ⟨i.val+1,nextIdx_bound μ i⟩

theorem prevIdx_bound (μ : YoungDiagram) (i : Fin (μ.card-1)) : i.val < μ.card := Nat.lt_of_lt_of_le i.isLt (Nat.sub_le μ.card 1)

def prevIdx (μ : YoungDiagram) (i : Fin (μ.card-1)) : Fin μ.card :=
  ⟨i.val,prevIdx_bound μ i⟩

def Descends (μ : YoungDiagram) (T : Standard μ) (i : Fin (μ.card-1)) : Prop :=
  rowAt μ T (prevIdx μ i)<rowAt μ T (nextIdx μ i)

instance (μ : YoungDiagram) (T : Standard μ) (i : Fin (μ.card-1)) : Decidable (Descends μ T i) :=
  Nat.decLt (rowAt μ T (prevIdx μ i)) (rowAt μ T (nextIdx μ i))

def descentSet (μ : YoungDiagram) (T : Standard μ) : Finset (Fin (μ.card-1)) :=
  Finset.univ.filter (Descends μ T)

def desc (μ : YoungDiagram) (T : Standard μ) : ℕ := (descentSet μ T).card

abbrev Labels (μ : YoungDiagram) (T : Standard μ) (q : ℕ) :=
  {f : Fin μ.card→Fin q // Monotone f ∧
    ∀ i, Descends μ T i → f (prevIdx μ i)<f (nextIdx μ i)}

noncomputable instance (μ : YoungDiagram) (T : Standard μ) (q : ℕ) : Fintype (Labels μ T q) :=
  Fintype.ofFinite _

/-- Exact Mathlib bounded semistandard tableau model. -/
def MathlibSSYT (μ : YoungDiagram) (q : ℕ) :=
  {T : SemistandardYoungTableau μ // ∀ i j,(i,j)∈μ → T i j<q}

noncomputable def mathlibSSYTEquiv (μ : YoungDiagram) (q : ℕ) :
    MathlibSSYT μ q ≃ Semistandard μ q where
  toFun T := ⟨fun c=>⟨T.val c.val.1 c.val.2,T.property _ _ c.property⟩,by
    constructor
    · intro c d hr hc
      change T.val c.val.1 c.val.2≤T.val d.val.1 d.val.2
      rw [hr]
      exact T.val.row_weak_of_le hc d.property
    · intro c d hc hr
      change T.val c.val.1 c.val.2<T.val d.val.1 d.val.2
      rw [hc]
      exact T.val.col_strict hr d.property⟩
  invFun f := by
    let F : ℕ→ℕ→ℕ := fun i j=>if h:(i,j)∈μ then (f.val ⟨(i,j),h⟩).val else 0
    have inShape : ∀ i j (h:(i,j)∈μ),F i j=(f.val ⟨(i,j),h⟩).val := by
      intro i j h
      simp [F,h]
    refine ⟨⟨F,?_,?_,?_⟩,?_⟩
    · intro i j1 j2 h h2
      have h1 := μ.up_left_mem (le_refl i) h.le h2
      rw [inShape i j1 h1,inShape i j2 h2]
      exact f.property.1 _ _ rfl h.le
    · intro i1 i2 j h h2
      have h1 := μ.up_left_mem h.le (le_refl j) h2
      rw [inShape i1 j h1,inShape i2 j h2]
      exact f.property.2 _ _ rfl h
    · intro i j h
      simp [F,h]
    · intro i j h
      change F i j<q
      rw [inShape i j h]
      exact (f.val ⟨(i,j),h⟩).isLt
  left_inv T := by
    apply Subtype.ext
    ext i j
    change (if (i,j)∈μ then T.val i j else 0)=T.val i j
    by_cases h:(i,j)∈μ
    · simp [h]
    · simp [h,T.val.zeros h]
  right_inv f := by
    apply Subtype.ext
    funext c
    apply Fin.ext
    change (if h:(c.val.1,c.val.2)∈μ then (f.val ⟨(c.val.1,c.val.2),h⟩).val else 0)=(f.val c).val
    have h : (c.val.1,c.val.2)∈μ := c.property
    rw [dite_eq_left h]

/-- Sort an injective finite key by its order, yielding a canonical ranking. -/
noncomputable def sortedRank {A K : Type*} [Fintype A] [LinearOrder K]
    (key : A→K) (hk : Function.Injective key) : A≃Fin (Fintype.card A) := by
  classical
  let S:=Finset.univ.image key
  let e : A≃↥S := Equiv.ofBijective (fun a=>⟨key a,by simp [S]⟩) ⟨
    fun a b h=>hk (congrArg Subtype.val h),by
      intro b
      obtain ⟨a,_,ha⟩:=Finset.mem_image.mp b.property
      exact ⟨a,Subtype.ext ha⟩⟩
  have hc : S.card=Fintype.card A := by
    dsimp [S]
    rw [Finset.card_image_of_injective _ hk,card_univ]
  exact e.trans (S.orderIsoOfFin hc).symm.toEquiv

theorem sortedRank_lt_iff {A K : Type*} [Fintype A] [LinearOrder K]
    (key : A→K) (hk : Function.Injective key) (x y : A) :
    sortedRank key hk x<sortedRank key hk y ↔ key x<key y := by
  classical
  unfold sortedRank
  simp
  rfl

abbrev TableKey := Lex (ℕ × Lex (OrderDual ℕ × ℕ))

def tableauKey {μ : YoungDiagram} {q : ℕ} (f : Cell μ→Fin q) (c : Cell μ) : TableKey :=
  toLex ((f c).val,toLex (OrderDual.toDual c.val.1,c.val.2))

theorem tableauKey_injective {μ : YoungDiagram} {q : ℕ} (f : Cell μ→Fin q) :
    Function.Injective (tableauKey f) := by
  intro c d h
  apply Subtype.ext
  exact Prod.ext (congrArg (fun z:TableKey=>(ofLex (ofLex z).2).1) h)
    (congrArg (fun z:TableKey=>(ofLex (ofLex z).2).2) h)

theorem tableauKey_lt {μ : YoungDiagram} {q : ℕ}
    (f : Cell μ→Fin q) (c d : Cell μ) :
    tableauKey f c<tableauKey f d ↔
      f c<f d ∨ f c=f d ∧ (d.val.1<c.val.1 ∨ c.val.1=d.val.1 ∧ c.val.2<d.val.2) := by
  simp only [tableauKey,Prod.Lex.toLex_lt_toLex]
  simp only [Fin.lt_def,Fin.ext_iff]
  rfl

theorem semistandard_comparable {μ : YoungDiagram} {q : ℕ}
    (f : Semistandard μ q) {c d : Cell μ} (h : c ≤ d) :
    f.val c≤f.val d := by
  have hc : c.val.1≤d.val.1 := h.1
  have hd : c.val.2≤d.val.2 := h.2
  let e : Cell μ:=⟨(d.val.1,c.val.2),μ.up_left_mem (le_refl _) hd d.property⟩
  have hce : f.val c≤f.val e := by
    rcases eq_or_lt_of_le hc with he|he
    · have hEq:c=e:=Subtype.ext (Prod.ext he rfl)
      rw [hEq]
    · exact le_of_lt (f.property.2 c e rfl he)
  exact le_trans hce (f.property.1 e d rfl hd)

theorem semistandard_strict_rows {μ : YoungDiagram} {q : ℕ}
    (f : Semistandard μ q) {c d : Cell μ} (h : c ≤ d) (hr:c.val.1<d.val.1) :
    f.val c<f.val d := by
  let e : Cell μ:=⟨(d.val.1,c.val.2),μ.up_left_mem (le_refl _) h.2 d.property⟩
  exact lt_of_lt_of_le (f.property.2 c e rfl hr) (f.property.1 e d rfl h.2)

noncomputable def standardize {μ : YoungDiagram} {q : ℕ} (f : Semistandard μ q) : Standard μ := by
  let r := (sortedRank (tableauKey f.val) (tableauKey_injective f.val)).trans
      (finCongr (by simp : Fintype.card (Cell μ)=μ.card))
  refine ⟨r,?_⟩
  intro c d h
  by_cases he:c=d
  · simp [he]
  · apply le_of_lt
    change (sortedRank (tableauKey f.val) (tableauKey_injective f.val) c).val < (sortedRank (tableauKey f.val) (tableauKey_injective f.val) d).val
    apply (sortedRank_lt_iff (tableauKey f.val) (tableauKey_injective f.val) c d).mpr
    rw [tableauKey_lt]
    by_cases hr:c.val.1<d.val.1
    · exact Or.inl (semistandard_strict_rows f h hr)
    · have hre:c.val.1=d.val.1 := by exact le_antisymm (show c.val.1≤d.val.1 from h.1) (le_of_not_gt hr)
      rcases eq_or_lt_of_le (semistandard_comparable f h) with heq|hlt
      · right; refine ⟨heq,Or.inr ⟨hre,?_⟩⟩
        exact lt_of_le_of_ne (show c.val.2≤d.val.2 from h.2) (fun hce=>he (Subtype.ext (Prod.ext hre hce)))
      · exact Or.inl hlt

theorem standardize_lt_iff {μ : YoungDiagram} {q : ℕ}
    (f : Semistandard μ q) (c d : Cell μ) :
    (standardize f).val c<(standardize f).val d ↔ tableauKey f.val c<tableauKey f.val d := by
  exact sortedRank_lt_iff (tableauKey f.val) (tableauKey_injective f.val) c d

#print axioms mathlibSSYTEquiv
#print axioms standardize_lt_iff
end BrentiHilbert
