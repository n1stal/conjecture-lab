module
public import SourceFidelity
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLin
@[expose] public section
namespace SuperStandardIncidence
open Finset Matrix
open scoped BigOperators

abbrev SourceRows (n i : ℕ) := {A : Finset (Fin n) // A.card ≤ i ∧ SourceSuperStandard A}
abbrev SourceCols (n j : ℕ) := {B : Finset (Fin n) // B.card = j ∧ SourceStandard B}

def sourceMatrix (n i j : ℕ) : Matrix (SourceRows n i) (SourceCols n j) ℤ :=
  fun A B => if A.val ⊆ B.val then 1 else 0

def IndexOne {R C : Type*} [fr : Fintype R] (M : Matrix R C ℤ) : Prop :=
  ∀ y : C → ℤ,
    (∃ c : R → ℚ, ∀ B, (∑ A,c A*(M A B:ℚ)) = (y B:ℚ)) →
    ∃ d : R → ℤ, ∀ B, (∑ A,d A*M A B) = y B

theorem row_iff_source {n i : ℕ} (a : Word n) :
    RowFamily n i a ↔ (support a).card ≤ i ∧ SourceSuperStandard (support a) := by
  unfold RowFamily
  rw [weight_support,superstandard_iff_source]

theorem std_iff_source {n j : ℕ} (a : Word n) :
    StdFamily n j a ↔ (support a).card=j ∧ SourceStandard (support a) := by
  unfold StdFamily
  rw [weight_support,standard_iff_source]

def rowEquiv (n i : ℕ) : {a : Word n // RowFamily n i a} ≃ SourceRows n i where
  toFun a := ⟨support a.val,(row_iff_source a.val).mp a.property⟩
  invFun A := ⟨wordOf A.val,(row_iff_source _).mpr (by rw [support_wordOf]; exact A.property)⟩
  left_inv a := Subtype.ext (wordOf_support a.val)
  right_inv A := Subtype.ext (support_wordOf A.val)

def colEquiv (n j : ℕ) : {a : Word n // StdFamily n j a} ≃ SourceCols n j where
  toFun a := ⟨support a.val,(std_iff_source a.val).mp a.property⟩
  invFun A := ⟨wordOf A.val,(std_iff_source _).mpr (by rw [support_wordOf]; exact A.property)⟩
  left_inv a := Subtype.ext (wordOf_support a.val)
  right_inv A := Subtype.ext (support_wordOf A.val)

theorem cols_mu {n j : ℕ} (hj : 2*j≤n) : Nat.card (SourceCols n j) = mu n j := by
  rw [←Nat.card_congr (colEquiv n j),standard_card_mu hj]

theorem rowFamily_mono {n i j : ℕ} (hij : i≤j) (a : Word n) (h : RowFamily n i a) :
    RowFamily n j a := ⟨h.1.trans hij,h.2⟩

theorem row_subset_weight {n} (a b : Word n) (h : support a ⊆ support b) :
    weight a≤weight b := by
  rw [weight_support,weight_support]
  exact card_le_card h

theorem eval_zero_of_weight {n} (a b : Word n) (h : weight b<weight a) :
    evalEntry a b=0 := by
  rw [evalEntry_eq_subset,ite_eq_right]
  intro hs
  exact (not_le_of_gt h) (row_subset_weight _ _ hs)

theorem sourceMatrix_zero_of_weight {n i j : ℕ} (A : SourceRows n i) (B : SourceCols n j)
    (h : j<A.val.card) : sourceMatrix n i j A B = 0 := by
  unfold sourceMatrix
  rw [ite_eq_right]
  intro hs
  have he:=card_le_card hs
  rw [B.property.1] at he
  omega

end SuperStandardIncidence
