module
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
@[expose] public section
open Finset Matrix Polynomial
open scoped Kronecker ComplexConjugate ComplexOrder
namespace HildebrandPhysical
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Transpose only the first physical factor, in the product basis. -/
def pt (X : Matrix (ι × κ) (ι × κ) ℂ) :
    Matrix (ι × κ) (ι × κ) ℂ := fun p q => X (q.1,p.2) (p.1,q.2)

/-- Unnormalized projector associated with a rectangular bipartite amplitude. -/
def pure (B : Matrix κ ι ℂ) : Matrix (ι × κ) (ι × κ) ℂ :=
  fun p q => B p.2 p.1 * conj (B q.2 q.1)

/-- Physical swap on two copies of the smaller factor. -/
def swap : Matrix (ι × ι) (ι × ι) ℂ :=
  fun p q => if q=p.swap then 1 else 0

theorem swap_mul {ζ : Type*} (A : Matrix (ι × ι) ζ ℂ) (p : ι × ι) (q : ζ) :
    ((swap (ι := ι)) * A) p q = A p.swap q := by
  simp [Matrix.mul_apply,swap,ite_mul]

theorem mul_swap {ζ : Type*} (A : Matrix ζ (ι × ι) ℂ) (p : ζ) (q : ι×ι) :
    (A * (swap (ι := ι))) p q = A p q.swap := by
  have h (z : ι × ι) : q=z.swap ↔ z=q.swap := by
    constructor <;> intro hz
    · rw [hz]; simp
    · rw [hz]; simp
  simp [Matrix.mul_apply,swap,mul_ite,h]

theorem swap_mul_kron (A B : Matrix ι ι ℂ) :
    swap * (A ⊗ₖ B) = (B ⊗ₖ A) * swap := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [swap_mul,mul_swap,mul_comm]

theorem pure_pt_factor (B : Matrix κ ι ℂ) :
    pt (pure B) = ((1 : Matrix ι ι ℂ) ⊗ₖ B) * swap *
       ((1 : Matrix ι ι ℂ) ⊗ₖ Bᴴ) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  rw [Matrix.mul_apply]
  simp_rw [mul_swap]
  simp [Fintype.sum_prod_type,pt,pure,Matrix.one_apply,Matrix.conjTranspose_apply,mul_ite,ite_mul]

theorem pure_pt_hermitian (B : Matrix κ ι ℂ) : (pt (pure B)).IsHermitian := by
  apply Matrix.IsHermitian.ext; intro p q
  simp [pt,pure,mul_comm]

theorem pure_pt_charpoly_reduce (B : Matrix κ ι ℂ)
    (hd : Fintype.card ι ≤ Fintype.card κ) :
    (pt (pure B)).charpoly =
      X ^ (Fintype.card (ι × κ) - Fintype.card (ι × ι)) *
      (swap * ((1 : Matrix ι ι ℂ) ⊗ₖ (Bᴴ * B))).charpoly := by
  have h : Fintype.card (ι × ι) ≤ Fintype.card (ι × κ) := by
    simpa only [Fintype.card_prod] using Nat.mul_le_mul_left (Fintype.card ι) hd
  rw [pure_pt_factor,Matrix.mul_assoc,Matrix.charpoly_mul_comm_of_le _ _ h]
  congr 2
  rw [Matrix.mul_assoc,← Matrix.mul_kronecker_mul,one_mul]

end
end HildebrandPhysical

