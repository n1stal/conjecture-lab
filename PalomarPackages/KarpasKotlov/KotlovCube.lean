module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Finset.Sort
public import Mathlib.Logic.Relation

@[expose] public section

/-! Literal Boolean cube and ordinary graph components. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace KotlovOrientation
open Finset

abbrev Vertex (n : ℕ) := Fin n → Bool

def flip {n : ℕ} (x : Vertex n) (i : Fin n) : Vertex n :=
  fun j => if j = i then !x j else x j

def flipSet {n : ℕ} (J : Finset (Fin n)) (x : Vertex n) : Vertex n :=
  fun i => if i ∈ J then !x i else x i

@[simp] theorem flip_same {n : ℕ} (x : Vertex n) (i : Fin n) :
    flip x i i = !x i := by simp [flip]

theorem flip_other {n : ℕ} (x : Vertex n) (i j : Fin n) (h : j ≠ i) :
    flip x i j = x j := by simp [flip,h]

@[simp] theorem flip_twice {n : ℕ} (x : Vertex n) (i : Fin n) :
    flip (flip x i) i = x := by
  funext j
  by_cases h : j = i
  · subst j
    simp [flip]
  · simp [flip,h]

theorem flip_comm {n : ℕ} (x : Vertex n) (i j : Fin n) :
    flip (flip x i) j = flip (flip x j) i := by
  by_cases hij : i = j
  · subst j
    rfl
  · funext q
    by_cases hi : q = i
    · subst q
      simp [flip,hij]
    · by_cases hj : q = j
      · subst q
        simp [flip,Ne.symm hij]
      · simp [flip,hi,hj]

def flipEquiv {n : ℕ} (i : Fin n) : Vertex n ≃ Vertex n where
  toFun x := flip x i
  invFun x := flip x i
  left_inv x := flip_twice x i
  right_inv x := flip_twice x i

@[simp] theorem flipSet_empty {n : ℕ} (x : Vertex n) : flipSet ∅ x = x := by
  funext j
  simp [flipSet]

@[simp] theorem flipSet_twice {n : ℕ} (J : Finset (Fin n)) (x : Vertex n) :
    flipSet J (flipSet J x) = x := by
  funext i
  by_cases h : i ∈ J <;> simp [flipSet,h]

theorem flipSet_insert {n : ℕ} {J : Finset (Fin n)} {i : Fin n}
    (hi : i ∉ J) (x : Vertex n) :
    flipSet (insert i J) x = flipSet J (flip x i) := by
  funext j
  by_cases hji : j = i
  · subst j
    simp [flipSet,flip,hi]
  · simp [flipSet,flip,hji]

def Adj {n : ℕ} (x y : Vertex n) : Prop := ∃ i : Fin n, y = flip x i

theorem adj_symm {n : ℕ} {x y : Vertex n} (h : Adj x y) : Adj y x := by
  obtain ⟨i,rfl⟩ := h
  exact ⟨i,(flip_twice x i).symm⟩

/-- The ordinary edges of the subgraph induced by G. -/
def Link {n : ℕ} (G : Finset (Vertex n)) (x y : Vertex n) : Prop :=
  x ∈ G ∧ y ∈ G ∧ Adj x y

def Reach {n : ℕ} (G : Finset (Vertex n)) (x y : Vertex n) : Prop :=
  Relation.ReflTransGen (Link G) x y

noncomputable def component {n : ℕ} (G : Finset (Vertex n)) (a : Vertex n) :
    Finset (Vertex n) := by
  classical
  exact G.filter (Reach G a)

theorem mem_component {n : ℕ} {G : Finset (Vertex n)} {a x : Vertex n} :
    x ∈ component G a ↔ x ∈ G ∧ Reach G a x := by
  classical
  simp [component]

theorem component_subset {n : ℕ} (G : Finset (Vertex n)) (a : Vertex n) :
    component G a ⊆ G := by
  intro x hx
  exact (mem_component.mp hx).1

theorem anchor_mem {n : ℕ} {G : Finset (Vertex n)} {a : Vertex n}
    (ha : a ∈ G) : a ∈ component G a :=
  mem_component.mpr ⟨ha,Relation.ReflTransGen.refl⟩

theorem component_flip {n : ℕ} {G : Finset (Vertex n)} {a x : Vertex n}
    (hx : x ∈ component G a) (i : Fin n) (hy : flip x i ∈ G) :
    flip x i ∈ component G a := by
  obtain ⟨hxG,hreach⟩ := mem_component.mp hx
  exact mem_component.mpr ⟨hy, hreach.tail ⟨hxG,hy,⟨i,rfl⟩⟩⟩

/-- A literal k-dimensional coordinate face; all 2^k points must be present.
The embedding enumerates its distinct k free coordinates. -/
def HasDirection {n k : ℕ} (C : Finset (Vertex n)) (a : Fin k ↪ Fin n) : Prop :=
  ∃ x : Vertex n, ∀ I : Finset (Fin k), flipSet (I.map a) x ∈ C

theorem direction_as_set {n k : ℕ} (C : Finset (Vertex n))
    (h : ∀ a : Fin k ↪ Fin n, HasDirection C a)
    (J : Finset (Fin n)) (hJ : J.card = k) :
    ∃ x : Vertex n, ∀ I : Finset (Fin n), I ⊆ J → flipSet I x ∈ C := by
  classical
  let e : Fin k ≃ J := (Fintype.equivFinOfCardEq ((Fintype.card_coe J).trans hJ)).symm
  let a : Fin k ↪ Fin n := e.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  obtain ⟨x,hx⟩ := h a
  refine ⟨x,?_⟩
  intro I hI
  let T : Finset (Fin k) := univ.filter (fun i => a i ∈ I)
  have hm : T.map a = I := by
    ext j
    constructor
    · intro hj
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hj
      exact (Finset.mem_filter.mp hi).2
    · intro hj
      let z : J := ⟨j,hI hj⟩
      let i := e.symm z
      have hi : a i = j := by
        change (e (e.symm z)).val = j
        simp [z]
      exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨mem_univ _,hi.symm ▸ hj⟩,hi⟩
  rw [← hm]
  exact hx T

@[simp] theorem card_vertex (n : ℕ) : Fintype.card (Vertex n) = 2^n := by
  simp [Vertex,Fintype.card_fun]

end KotlovOrientation
