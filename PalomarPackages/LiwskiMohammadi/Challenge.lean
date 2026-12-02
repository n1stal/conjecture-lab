module
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.Combinatorics.Matroid.Circuit
public import Mathlib.Combinatorics.Matroid.IndepAxioms
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
@[expose] public section
namespace LM
abbrev Ground := Fin 6
abbrev F := Finset Ground
abbrev Val := F → ℤ

def U : F := {0,1}
def A : F := {0,1,2,3}
def B : F := {0,1,4,5}
def X : Finset F := {{0,2,3},{1,2,3},{0,4,5},{1,4,5},{2,3,4,5}}
def fam (M : Matroid Ground) : Prop :=
  M.E = Set.univ ∧ ∀ C ∈ X, M.IsCircuit (C : Set Ground)
def Greatest (M : Matroid Ground) : Prop :=
  fam M ∧ ∀ N : Matroid Ground, fam N → ∀ I : Set Ground, N.Indep I → M.Indep I
def Proper : List F → Prop
  | [] => True
  | C::s => C ∈ X ∧ Proper s ∧ ¬ C ⊆ s.foldr (· ∪ ·) ∅
def seqVal (D : F) (s : List F) : ℤ := (D ∪ s.foldr (· ∪ ·) ∅).card - s.length
def Initial (v : Val) : Prop :=
  ∀ D, (∀ s, Proper s → v D ≤ seqVal D s) ∧ ∃ s, Proper s ∧ v D = seqVal D s

def Rule1 (v w : Val) : Prop := ∃ C D E : F, E ∈ X ∧ C ∩ D ⊆ E ∧
  v (C ∪ D) > v C + v D - min ((C ∩ D).card : ℤ) (E.card - 1 : ℤ) ∧
  w = Function.update v (C ∪ D) (v C + v D - min ((C ∩ D).card : ℤ) (E.card - 1 : ℤ))
def Rule2 (v w : Val) : Prop := ∃ C D : F, C ⊂ D ∧ v C > v D ∧ w = Function.update v C (v D)
def Rule3 (v w : Val) : Prop := ∃ C D : F, D ⊂ C ∧ v C > v D + (C \ D).card ∧
  w = Function.update v C (v D + (C \ D).card)
def Step (v w : Val) : Prop :=
  Rule1 v w ∨ ((¬ ∃ w', Rule1 v w') ∧ Rule2 v w) ∨
  ((¬ ∃ w', Rule1 v w') ∧ (¬ ∃ w', Rule2 v w') ∧ Rule3 v w)
def Terminal (v : Val) : Prop := ¬ ∃ w, Step v w
def Submod (v : Val) : Prop := ∀ C D, v (C ∪ D) + v (C ∩ D) ≤ v C + v D
def Refined (v : Val) : Prop := ∃ v₀, Initial v₀ ∧ Relation.ReflTransGen Step v₀ v ∧ Terminal v

theorem liwski_mohammadi_conjecture_6_11_false :
    (∃ M : Matroid Ground, Greatest M) ∧
      (∃! M : Matroid Ground, fam M ∧ ∀ N : Matroid Ground, fam N →
        (∀ I : Set Ground, M.Indep I → N.Indep I) →
        (∀ I : Set Ground, N.Indep I → M.Indep I)) ∧
      (∃ v : Val, Initial v ∧ Terminal v) ∧
      (∃ v : Val, Refined v) ∧
      ∀ v, Refined v → ¬ Submod v := by sorry
end LM
