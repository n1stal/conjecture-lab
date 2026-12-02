module
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.Fintype.Powerset
public import CapeRank

open scoped BigOperators
@[expose] public section
namespace CapeZemel
noncomputable section
open Equiv Matrix MvPolynomial

abbrev Column (n : ℕ) := Finset (Fin n)
abbrev Poly (n : ℕ) := MvPolynomial (Fin n × Fin n) ℚ

def colEquiv {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Column n) where
  toFun U := U.map σ.toEmbedding
  invFun U := U.map σ.symm.toEmbedding
  left_inv U := by ext i; simp
  right_inv U := by ext i; simp

def colMatrix {n : ℕ} (U : Column n) : Matrix (Fin U.card) (Fin U.card) (Poly n) :=
  fun i j => X (Fin.castLE (Finset.card_le_univ U |>.trans_eq (Fintype.card_fin n)) i,
    ((U.orderIsoOfFin rfl) j).val)

def minor {n : ℕ} (U : Column n) : Poly n := (colMatrix U).det

def matrixRename {n : ℕ} (σ : Equiv.Perm (Fin n)) : Poly n ≃ₐ[ℚ] Poly n :=
  MvPolynomial.renameEquiv ℚ ((Equiv.refl (Fin n)).prodCongr σ)

def subColEquiv {n : ℕ} (σ : Equiv.Perm (Fin n)) (U : Column n) :
    U ≃ colEquiv σ U where
  toFun i := ⟨σ i.val, by simp [colEquiv, i.property]⟩
  invFun i := ⟨σ.symm i.val, by
    have h := i.property
    change i.val ∈ U.map σ.toEmbedding at h
    simpa using h⟩
  left_inv i := by ext; simp
  right_inv i := by ext; simp

def colOrderPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) (U : Column n) :
    Fin U.card ≃ Fin (colEquiv σ U).card :=
  (U.orderIsoOfFin rfl).toEquiv.trans
    ((subColEquiv σ U).trans ((colEquiv σ U).orderIsoOfFin rfl).toEquiv.symm)

theorem colCard {n : ℕ} (σ : Equiv.Perm (Fin n)) (U : Column n) :
    U.card = (colEquiv σ U).card := by simp [colEquiv]

theorem rename_minor {n : ℕ} (σ : Equiv.Perm (Fin n)) (U : Column n) :
    ∃ e : ℚˣ, matrixRename σ (minor U) = (e : ℚ) • minor (colEquiv σ U) := by
  let rowEq : Fin U.card ≃ Fin (colEquiv σ U).card := {
    toFun := Fin.cast (colCard σ U)
    invFun := Fin.cast (colCard σ U).symm
    left_inv := by intro i; simp
    right_inv := by intro i; simp }
  let p := colOrderPerm σ U
  let q : Equiv.Perm (Fin U.card) := p.trans rowEq.symm
  have H : (colMatrix U).map (matrixRename σ).toRingHom =
      ((colMatrix (colEquiv σ U)).submatrix rowEq rowEq).submatrix id q := by
    apply Matrix.ext; intro i j
    simp [colMatrix, matrixRename, rowEq, q, p, colOrderPerm, subColEquiv]
    apply Fin.ext; rfl
  unfold minor
  rw [AlgEquiv.map_det]
  change ∃ e : ℚˣ, ((colMatrix U).map (matrixRename σ).toRingHom).det =
    (e : ℚ) • (colMatrix (colEquiv σ U)).det
  rw [H, Matrix.det_permute', Matrix.det_submatrix_equiv_self]
  refine ⟨Units.map (Int.castRingHom ℚ).toMonoidHom (Equiv.Perm.sign q), ?_⟩
  simp [Algebra.smul_def]

end
end CapeZemel
