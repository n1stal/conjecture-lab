module
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
@[expose] public section
noncomputable section
open Set Submodule BigOperators
namespace DeterminantalKneser
variable {K : Type*} [Field K] {n : ℕ}

/-- Quotient along a vector with nonzero distinguished coordinate. -/
def projAlong (w : Fin (n+1) → K) : (Fin (n+1) → K) →ₗ[K] (Fin n → K) where
  toFun v j := v j.succ - (v 0 / w 0) * w j.succ
  map_add' x y := by ext j; simp [add_div]; ring
  map_smul' c x := by ext j; simp [smul_eq_mul,mul_div_assoc]; ring

@[simp] theorem projAlong_apply (w v : Fin (n+1) → K) (j : Fin n) :
    projAlong w v j = v j.succ - (v 0 / w 0) * w j.succ := rfl

theorem projAlong_surjective (w : Fin (n+1) → K) : Function.Surjective (projAlong w) := by
  intro v
  refine ⟨Fin.cons 0 v,?_⟩
  ext j
  simp

theorem projAlong_ker (w : Fin (n+1) → K) (hw : w 0 ≠ 0) (v : Fin (n+1) → K) :
    projAlong w v = 0 ↔ v = (v 0 / w 0) • w := by
  constructor
  · intro hv
    ext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [smul_eq_mul,div_mul_cancel₀ _ hw]
    · have h := congrFun hv j
      simpa [sub_eq_zero,smul_eq_mul] using h
  · intro hv
    ext j
    rw [projAlong_apply]
    nth_rw 1 [hv]
    simp [smul_eq_mul]

/-- Exact determinant after eliminating the first row's nonpivot coordinates. -/
theorem projAlong_det (w : Fin (n+1) → K) (hw : w 0 ≠ 0)
    (v : Fin n → Fin (n+1) → K) :
    Matrix.det (Matrix.of (Fin.cons w v)) =
      w 0 * Matrix.det (Matrix.of (fun j => projAlong w (v j))) := by
  classical
  let M : Matrix (Fin (n+1)) (Fin (n+1)) K := Matrix.of (Fin.cons w v)
  let E : Matrix (Fin (n+1)) (Fin (n+1)) K :=
    fun i j => if i = j then 1 else if i = 0 then -(w j / w 0) else 0
  have hE : E.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular (show E.IsUpperTriangular from ?_)]
    · simp [E]
    · intro i j hij
      have hne : i ≠ j := ne_of_gt hij
      have hi : i ≠ 0 := by
        intro h; subst i; exact (not_lt_of_ge (Fin.zero_le _) hij)
      simp [E,hne,hi]
  have hcol0 : ∀ i, (M*E) i 0 = M i 0 := by
    intro i
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simp [E]
  have hcolS : ∀ i (j : Fin n), (M*E) i j.succ =
      M i j.succ - (M i 0 / w 0) * w j.succ := by
    intro i j
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simp [E, Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero j), Finset.sum_ite_eq']
    ring
  have hrow0 : ∀ j : Fin n, (M*E) 0 j.succ = 0 := by
    intro j
    rw [hcolS]
    simp [M,div_self hw]
  have hsub : (M*E).submatrix Fin.succ Fin.succ =
      Matrix.of (fun j => projAlong w (v j)) := by
    ext i j
    simp only [Matrix.submatrix_apply, hcolS]
    rfl
  calc
    M.det = (M*E).det := by rw [Matrix.det_mul,hE,mul_one]
    _ = w 0 * Matrix.det (Matrix.of (fun j => projAlong w (v j))) := by
      rw [Matrix.det_succ_row_zero,Fin.sum_univ_succ]
      simp [hrow0,hcol0,hsub]
      left; rfl
end DeterminantalKneser
