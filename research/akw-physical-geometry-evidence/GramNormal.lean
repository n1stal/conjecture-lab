module
public import Physical
@[expose] public section
open Finset Matrix Polynomial
open scoped Kronecker ComplexConjugate ComplexOrder
namespace HildebrandPhysical
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem kron_unitary_inv (U : unitary (Matrix ι ι ℂ)) :
    ((U : Matrix ι ι ℂ) ⊗ₖ (U : Matrix ι ι ℂ)) *
    (star (U : Matrix ι ι ℂ) ⊗ₖ star (U : Matrix ι ι ℂ))=1 := by
  rw [← Matrix.mul_kronecker_mul]
  have hh : (U : Matrix ι ι ℂ) * star (U : Matrix ι ι ℂ) = 1 := U.property.2
  rw [hh,Matrix.one_kronecker_one]

theorem conjugate_swap_gram {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    (swap * ((1 : Matrix ι ι ℂ) ⊗ₖ A)).charpoly =
    (swap * ((1 : Matrix ι ι ℂ) ⊗ₖ diagonal
      (fun i : ι => (hA.eigenvalues i : ℂ)))).charpoly := by
  let U := hA.eigenvectorUnitary
  let V : Matrix ι ι ℂ := U
  let d : Matrix ι ι ℂ := diagonal (fun i : ι => (hA.eigenvalues i : ℂ))
  have hdiag : A = V * d * star V := by
    simpa [d,V,U,Unitary.conjStarAlgAut_apply,Function.comp_def] using hA.spectral_theorem
  have hunit : star V * V = 1 := U.property.1
  have hAV : A * V = V * d := by
    rw [hdiag,Matrix.mul_assoc,hunit,Matrix.mul_one]
  have hnon : (V ⊗ₖ V).det ≠ 0 := by
    have he := congrArg Matrix.det (kron_unitary_inv U)
    rw [Matrix.det_mul,Matrix.det_one] at he
    intro hom
    change (V ⊗ₖ V).det * _ = 1 at he
    rw [hom,zero_mul] at he
    exact zero_ne_one he
  apply Matrix.charpoly_eq_of_mul_eq_mul hnon
  change swap * ((1 : Matrix ι ι ℂ) ⊗ₖ A) * (V⊗ₖV) =
    (V⊗ₖV) * (swap * ((1 : Matrix ι ι ℂ)⊗ₖd))
  rw [Matrix.mul_assoc,← Matrix.mul_kronecker_mul,Matrix.one_mul,hAV,
    ← Matrix.mul_assoc,← swap_mul_kron V V,Matrix.mul_assoc,
    ← Matrix.mul_kronecker_mul,Matrix.mul_one]

/-- Symmetric weighted flip, already in a Schmidt coefficient frame. -/
def weightedSwap (s : ι → ℂ) : Matrix (ι × ι) (ι × ι) ℂ :=
  fun p q => if q = p.swap then s p.1 * s p.2 else 0

theorem root_swap_charpoly (s : ι → ℂ) :
    (swap * ((1 : Matrix ι ι ℂ) ⊗ₖ diagonal (fun i => (s i)^2))).charpoly =
       (weightedSwap s).charpoly := by
  let K : Matrix (ι×ι) (ι×ι) ℂ := (1 : Matrix ι ι ℂ) ⊗ₖ diagonal s
  have hK : K*K = (1 : Matrix ι ι ℂ) ⊗ₖ diagonal (fun i => (s i)^2) := by
    dsimp [K]
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
    simp [pow_two]
  have hKdiag : K = diagonal (fun p : ι × ι => s p.2) := by
    ext ⟨i,j⟩ ⟨k,l⟩
    by_cases hik : i=k <;> by_cases hjl : j=l <;> simp [K,hik,hjl,Matrix.one_apply,Matrix.diagonal_apply]
  have he : K*swap*K = weightedSwap s := by
    rw [hKdiag]
    ext ⟨i,j⟩ ⟨k,l⟩
    simp [Matrix.mul_diagonal,Matrix.diagonal_mul,swap,weightedSwap,ite_mul,mul_ite]
    split <;> simp_all [mul_comm]
  rw [← hK,← Matrix.mul_assoc, Matrix.charpoly_mul_comm (swap*K) K,← Matrix.mul_assoc,he]

end
end HildebrandPhysical
