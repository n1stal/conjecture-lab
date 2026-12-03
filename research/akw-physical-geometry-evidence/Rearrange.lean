module
public import Physical
public import BirkhoffFinite
@[expose] public section
open Finset Matrix
open scoped BigOperators ComplexConjugate ComplexOrder
namespace HildebrandPhysical
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def modSq (U : Matrix ι ι ℂ) : Matrix ι ι ℝ := fun i j => Complex.normSq (U i j)

theorem modSq_ds (U : unitary (Matrix ι ι ℂ)) :
    modSq (U : Matrix ι ι ℂ) ∈ doublyStochastic ℝ ι := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun _ _ => Complex.normSq_nonneg _,?_,?_⟩
  · intro i
    have h := congrArg (fun X : Matrix ι ι ℂ => X i i) U.property.2
    have e := congrArg Complex.re h
    simpa [modSq,Matrix.mul_apply,Matrix.conjTranspose_apply, Complex.mul_conj, Matrix.star_eq_conjTranspose] using e
  · intro j
    have h := congrArg (fun X : Matrix ι ι ℂ => X j j) U.property.1
    have e := congrArg Complex.re h
    simpa [modSq,Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.normSq_apply, Matrix.star_eq_conjTranspose] using e

theorem perm_pairing {A : Matrix ι ι ℝ} (ha : A ∈ doublyStochastic ℝ ι)
    (x d : ι → ℝ) (hp : ∀ σ : Equiv.Perm ι, 0 ≤ ∑ i, x (σ i)*d i) :
    0 ≤ ∑ i, (A *ᵥ x) i * d i := by
  obtain ⟨w,hw,_,he⟩ := exists_eq_sum_perm_of_mem_doublyStochastic ha
  rw [← he, Matrix.sum_mulVec]
  simp only [Matrix.smul_mulVec, Matrix.permMatrix_mulVec, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Function.comp_apply, Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_nonneg; intro σ _
  rw [← Finset.mul_sum]; exact mul_nonneg (hw σ) (hp σ)

def diagR (x : ι → ℝ) : Matrix ι ι ℂ := diagonal (fun i => (x i : ℂ))

theorem trace_diag_orbit (U : Matrix ι ι ℂ) (x d : ι → ℝ) :
    ((U * diagR x * star U * diagR d).trace).re =
       ∑ i, ((modSq U *ᵥ x) i * d i) := by
  have entry (i : ι) : (U * diagR x * star U * diagR d) i i =
      (∑ j, ((Complex.normSq (U i j) * x j : ℝ):ℂ)) * (d i : ℂ) := by
    unfold diagR
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    congr 1
    apply Finset.sum_congr rfl; intro j _
    rw [Matrix.mul_diagonal,Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
    change U i j * (x j : ℂ) * conj (U i j) = _
    rw [mul_right_comm,Complex.mul_conj,Complex.ofReal_mul]
  change (∑ i, (U * diagR x * star U * diagR d) i i).re = _
  simp_rw [entry,← Complex.ofReal_sum,← Complex.ofReal_mul]
  simp [Matrix.mulVec,dotProduct,modSq]

def permU (σ : Equiv.Perm ι) : unitary (Matrix ι ι ℂ) :=
  ⟨σ.permMatrix ℂ, by constructor <;>
    simp only [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_permMatrix,
      ← Matrix.permMatrix_mul,inv_mul_cancel,mul_inv_cancel,Matrix.permMatrix_one]⟩

theorem modSq_perm (σ : Equiv.Perm ι) :
    modSq ((permU σ : unitary (Matrix ι ι ℂ)) : Matrix ι ι ℂ) = σ.permMatrix ℝ := by
  ext i j
  simp [modSq,permU,PEquiv.toMatrix_apply,Equiv.toPEquiv_apply,apply_ite]

theorem all_diag_traces_iff (x d : ι → ℝ) :
    (∀ U : unitary (Matrix ι ι ℂ), 0 ≤
      (((U : Matrix ι ι ℂ) * diagR x * star (U : Matrix ι ι ℂ) * diagR d).trace).re) ↔
    ∀ σ : Equiv.Perm ι, 0 ≤ ∑ i, x (σ i)*d i := by
  constructor
  · intro h σ
    have q := h (permU σ)
    simpa only [trace_diag_orbit,modSq_perm,Matrix.permMatrix_mulVec,Function.comp_apply] using q
  · intro h U
    rw [trace_diag_orbit]
    exact perm_pairing (modSq_ds U) x d h

end
end HildebrandPhysical

