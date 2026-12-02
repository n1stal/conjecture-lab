module
public import MooreRecurrence
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section
namespace BinaryTwoClub
open Finset Matrix Polynomial
open scoped BigOperators

variable {K:Type*}[Field K][CharP K 2][Algebra (ZMod 2) K]

theorem zmod2_cases (x:ZMod 2) : x=0∨x=1 := by
  have h : ∀ x:ZMod 2,x=0∨x=1 := by decide
  exact h x
-- The preceding decision is over an arbitrary value, so use finite universal reflection.

omit [CharP K 2] in
theorem binarySum_basis {n:ℕ}(b:Module.Basis (Fin n) (ZMod 2) K)(s:Fin n→ZMod 2) :
    binarySum b s=b.equivFun.symm s := by
  rw [b.equivFun_symm_apply]
  unfold binarySum
  apply Finset.sum_congr rfl
  intro i _
  rcases zmod2_cases (s i) with h|h <;> simp [h]

omit [CharP K 2] in
theorem binarySum_linear {n:ℕ}(v:Fin n→K)(s:Fin n→ZMod 2)(f:K→ₗ[ZMod 2]K) :
    binarySum (fun j=>f (v j)) s=f (binarySum v s) := by
  unfold binarySum
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp

omit [CharP K 2] [Algebra (ZMod 2) K] in
theorem binarySum_poly {n:ℕ}(v w:Fin n→K)(s:Fin n→ZMod 2) :
    binarySum (fun j=>Polynomial.C (w j)+Polynomial.X*Polynomial.C (v j)) s =
      Polynomial.C (binarySum w s)+Polynomial.X*Polynomial.C (binarySum v s) := by
  unfold binarySum
  rw [map_sum,map_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp

variable [DecidableEq K]

omit [CharP K 2] [Algebra (ZMod 2) K] in
theorem prod_units_ite [Fintype K]{M:Type*}[CommMonoid M](g:K→M) :
    (∏ x:K, if x=0 then 1 else g x) = ∏ x:Kˣ,g (x:K) := by
  classical
  rw [show (∏ x:K, if x=0 then 1 else g x) = ∏ x∈(Finset.univ.filter (fun x:K=>x≠0)),g x by
    rw [Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro x _
    by_cases h:x=0 <;> simp [h]]
  rw [Finset.prod_subtype (p:=fun x:K=>x≠0) _ (by simp) g]
  exact (Fintype.prod_equiv unitsEquivNeZero _ _ (fun _=>rfl)).symm

theorem moore_basis_det [Fintype K]{n:ℕ}(b:Module.Basis (Fin n) (ZMod 2) K) :
    (moore b).det=∏ x:Kˣ,(x:K) := by
  classical
  rw [moore_product]
  unfold mooreProd
  rw [Fintype.prod_equiv b.equivFun.symm.toEquiv _ (fun x:K=>if x=0 then 1 else x)]
  · exact prod_units_ite _
  · intro s
    have hs : b.equivFun.symm s=0 ↔ s=0 := b.equivFun.symm.map_eq_zero_iff
    simp only [binarySum_basis,hs,LinearEquiv.coe_toEquiv]

theorem moore_basis_det_ne [Fintype K]{n:ℕ}(b:Module.Basis (Fin n) (ZMod 2) K) :
    (moore b).det≠0 := by
  rw [moore_basis_det]
  exact Finset.prod_ne_zero_iff.mpr fun x _=>Units.ne_zero x

theorem moore_poly_det [Fintype K]{n:ℕ}(b:Module.Basis (Fin n) (ZMod 2) K)
    (f:K→ₗ[ZMod 2]K) :
    (moore (fun j=>Polynomial.C (f (b j))+Polynomial.X*Polynomial.C (b j))).det =
      Polynomial.C ((moore b).det) * ∏ x:Kˣ, (Polynomial.X+Polynomial.C (f (x:K)/(x:K))) := by
  classical
  rw [moore_product]
  unfold mooreProd
  rw [Fintype.prod_equiv b.equivFun.symm.toEquiv _
    (fun x:K=>if x=0 then 1 else Polynomial.C (f x)+Polynomial.X*Polynomial.C x)]
  · rw [prod_units_ite,moore_basis_det,map_prod,←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro x _
    rw [mul_add,mul_comm (Polynomial.C (x:K)) Polynomial.X,←map_mul]
    have hx : (x:K)*(f (x:K)/(x:K))=f (x:K) := by
      rw [mul_comm,div_mul_cancel₀ _ (Units.ne_zero x)]
    rw [hx,add_comm]
  · intro s
    have hs : b.equivFun.symm s=0 ↔ s=0 := b.equivFun.symm.map_eq_zero_iff
    simp only [binarySum_poly,binarySum_linear,binarySum_basis,hs,LinearEquiv.coe_toEquiv]

noncomputable def mooreTransform {n:ℕ}(b:Module.Basis (Fin n) (ZMod 2) K)
    (f:K→ₗ[ZMod 2]K) : Matrix (Fin n) (Fin n) K :=
  moore (fun j=>f (b j))*(moore b)⁻¹

theorem mooreTransform_mul [Fintype K]{n:ℕ}(b:Module.Basis (Fin n) (ZMod 2) K)
    (f:K→ₗ[ZMod 2]K) :
    mooreTransform b f*moore b=moore (fun j=>f (b j)) := by
  rw [mooreTransform,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (moore_basis_det_ne b)),Matrix.mul_one]

omit [DecidableEq K] in
theorem moore_poly_matrix {n:ℕ}(b:Module.Basis (Fin n) (ZMod 2) K)
    (f:K→ₗ[ZMod 2]K) :
    moore (fun j=>Polynomial.C (f (b j))+Polynomial.X*Polynomial.C (b j)) =
      (moore (fun j=>f (b j))).map Polynomial.C +
      Matrix.diagonal (fun i:Fin n=>Polynomial.X^(2^i.val))*(moore b).map Polynomial.C := by
  ext i j
  simp only [moore,Matrix.of_apply,Matrix.add_apply,Matrix.map_apply,Matrix.diagonal_mul,
    add_pow_char_pow (p:=2),mul_pow,map_pow]

theorem moore_transform_product [Fintype K]{n:ℕ}(b:Module.Basis (Fin n) (ZMod 2) K)
    (f:K→ₗ[ZMod 2]K) :
    (Matrix.diagonal (fun i:Fin n=>Polynomial.X^(2^i.val)) +
       (mooreTransform b f).map Polynomial.C).det =
      ∏ x:Kˣ, (Polynomial.X+Polynomial.C (f (x:K)/(x:K))) := by
  let D : Matrix (Fin n) (Fin n) K[X] := Matrix.diagonal (fun i:Fin n=>Polynomial.X^(2^i.val))
  let A := mooreTransform b f
  let M := moore b
  have hm : (D+A.map Polynomial.C)*M.map Polynomial.C =
      moore (fun j=>Polynomial.C (f (b j))+Polynomial.X*Polynomial.C (b j)) := by
    rw [add_mul,←Matrix.map_mul,show A*M=moore (fun j=>f (b j)) from mooreTransform_mul b f,
      moore_poly_matrix,add_comm]
  have h := congrArg Matrix.det hm
  have hmap : (M.map Polynomial.C).det=Polynomial.C M.det := (Polynomial.C.map_det M).symm
  rw [Matrix.det_mul,hmap,moore_poly_det] at h
  exact mul_right_cancel₀ (show Polynomial.C M.det≠0 from Polynomial.C_ne_zero.mpr (moore_basis_det_ne b))
      (h.trans (mul_comm _ _))

#print axioms moore_transform_product
end BinaryTwoClub
