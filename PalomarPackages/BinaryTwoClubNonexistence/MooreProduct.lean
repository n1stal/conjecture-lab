module
public import MooreBasis
public import Mathlib.Logic.Equiv.Fin.Rotate

@[expose] public section
namespace BinaryTwoClub
open Finset Matrix Polynomial
open scoped BigOperators

variable {K:Type*}[Field K][CharP K 2][Algebra (ZMod 2) K][DecidableEq K][Fintype K]

omit [Algebra (ZMod 2) K] [DecidableEq K] in
theorem moore_frob_rows {n:ℕ}(hcard:Fintype.card K=2^n)(v:Fin n→K) :
    (moore v).map (frobenius K 2) = (moore v).submatrix (finRotate n) id := by
  cases n with
  | zero => ext i; exact Fin.elim0 i
  | succ n =>
    ext i j
    simp only [Matrix.map_apply,moore,Matrix.of_apply,Matrix.submatrix_apply,id_eq,frobenius_def]
    by_cases hi:i=Fin.last n
    · rw [hi,finRotate_last,Fin.val_last,Fin.val_zero,pow_zero,pow_one,←pow_mul,←pow_succ,←hcard,FiniteField.pow_card]
    · rw [coe_finRotate_of_ne_last hi,←pow_mul,pow_succ]

theorem mooreTransform_frob {n:ℕ}(hcard:Fintype.card K=2^n)
    (b:Module.Basis (Fin n) (ZMod 2) K)(f:K→ₗ[ZMod 2]K) :
    (mooreTransform b f).map (frobenius K 2) =
      (mooreTransform b f).submatrix (finRotate n) (finRotate n) := by
  let A := mooreTransform b f
  let M := moore b
  let F := moore (fun j=>f (b j))
  let r := finRotate n
  let N := M.submatrix r id
  have hAM : A*M=F := mooreTransform_mul b f
  have h1 : A.map (frobenius K 2)*N=F.submatrix r id := by
    rw [show N=M.map (frobenius K 2) from (moore_frob_rows hcard b).symm,←Matrix.map_mul,hAM]
    exact moore_frob_rows hcard _
  have h2 : A.submatrix r r * N=F.submatrix r id := by
    unfold N
    rw [Matrix.submatrix_mul_equiv A M r r id,hAM]
  have hN : IsUnit N.det := by
    rw [show N=M.map (frobenius K 2) from (moore_frob_rows hcard b).symm]
    have hm : (M.map (frobenius K 2)).det=(frobenius K 2) M.det :=
      ((frobenius K 2).map_det M).symm
    rw [hm,frobenius_def]
    exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ (moore_basis_det_ne b))
  have h := h1.trans h2.symm
  have he := congrArg (fun X=>X*N⁻¹) h
  simpa only [Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hN,Matrix.mul_one] using he

theorem mooreTransform_diag {n:ℕ}(hcard:Fintype.card K=2^n)
    (b:Module.Basis (Fin n) (ZMod 2) K)(f:K→ₗ[ZMod 2]K)
    (i j:Fin n)(hji:j.val=i.val+1) :
    mooreTransform b f j j=(mooreTransform b f i i)^2 := by
  have hj : finRotate n i=j := by
    cases n with
    | zero => exact Fin.elim0 i
    | succ n =>
      apply Fin.ext
      rw [coe_finRotate_of_ne_last]
      · exact hji.symm
      · intro hh
        have := j.isLt
        rw [hh,Fin.val_last] at hji
        omega
  have h := congrArg (fun M:Matrix (Fin n) (Fin n) K=>M i i) (mooreTransform_frob hcard b f)
  simpa only [Matrix.map_apply,Matrix.submatrix_apply,frobenius_def,hj] using h.symm

theorem exists_moore_slope_matrix {n:ℕ}(hcard:Fintype.card K=2^n)
    (b:Module.Basis (Fin n) (ZMod 2) K)(f:K→ₗ[ZMod 2]K) :
    ∃ A:Matrix (Fin n) (Fin n) K,
      (Matrix.diagonal (fun i:Fin n=>Polynomial.X^(2^i.val)) + A.map Polynomial.C).det =
        ∏ x:Kˣ,(Polynomial.X+Polynomial.C (f (x:K)/(x:K))) ∧
      (∀ i j:Fin n, j.val=i.val+1→A j j=(A i i)^2) := by
  exact ⟨mooreTransform b f,moore_transform_product b f,mooreTransform_diag hcard b f⟩

#print axioms exists_moore_slope_matrix
end BinaryTwoClub
