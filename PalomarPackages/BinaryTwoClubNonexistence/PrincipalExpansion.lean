module
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Algebra.Polynomial.Basic
@[expose] public section
namespace BinaryTwoClub
open Classical Finset Matrix Polynomial
noncomputable section
set_option linter.unusedSectionVars false

def principal {ι R:Type*} [DecidableEq ι] [Fintype ι] [CommRing R]
    (A:Matrix ι ι R)(S:Finset ι) : R :=
  (A.submatrix (Subtype.val : S→ι) (Subtype.val : S→ι)).det

theorem diagonal_add_expansion {ι R:Type*} [DecidableEq ι] [Fintype ι] [CommRing R]
    (A:Matrix ι ι R)(d:ι→R) :
    (diagonal d + A).det = ∑ S:Finset ι, (∏i∈Sᶜ,d i) * principal A S := by
  let D := (detRowAlternating : (ι→R) [⋀^ι]→ₗ[R] R)
  rw [add_comm]
  change D (fun i=>A i + diagonal d i)=_
  conv_lhs => rw [show (fun i=>A i + diagonal d i)=(fun i=>A i)+(fun i=>diagonal d i) from rfl]
  conv_lhs => rw [D.map_add_univ]
  apply sum_congr rfl
  intro S _
  have h : S.piecewise (fun i=>A i) (fun i=>diagonal d i) =
      fun i=>(if i∈S then 1 else d i) • S.piecewise (fun i=>A i) (fun i=>(1:Matrix ι ι R) i) i := by
    funext i j
    by_cases hi:i∈S
    · simp [Finset.piecewise,hi]
    · simp only [Finset.piecewise,hi,ite_false,Pi.smul_apply,smul_eq_mul]
      by_cases hij:i=j <;> simp [Matrix.one_apply,hij]
  rw [h,D.map_smul_univ]
  have hs:(∏i,if i∈S then (1:R) else d i)=∏i∈Sᶜ,d i := by
    calc
      _ = ∏i,if i∈Sᶜ then d i else 1 := by
        apply prod_congr rfl
        intro i _
        by_cases hi:i∈S <;> simp [hi]
      _ = _ := Finset.prod_ite_mem_eq _ _
  rw [hs]
  change (∏i∈Sᶜ,d i) * (Matrix.of (S.piecewise A (1:Matrix ι ι R))).det = _
  rw [show (Matrix.of (S.piecewise A (1:Matrix ι ι R))).det =
      principal A S from Matrix.det_piecewise_one_eq_submatrix_det A S]

theorem principal_map {ι R R':Type*} [DecidableEq ι] [Fintype ι] [CommRing R] [CommRing R']
    (f:R→+*R') (A:Matrix ι ι R)(S:Finset ι) :
    principal (A.map f) S=f (principal A S) := by
  unfold principal
  change ((A.submatrix (Subtype.val : S→ι) (Subtype.val : S→ι)).map f).det = _
  exact (RingHom.map_det f _).symm

def powerWeight {n:ℕ} (S:Finset (Fin n)) : ℕ := ∑ i∈S,2^i.val

def dicksonPolynomial {K:Type*} [CommRing K] {n:ℕ}
    (A:Matrix (Fin n) (Fin n) K) : K[X] :=
  (Matrix.diagonal (fun i:Fin n=>(Polynomial.X:K[X])^(2^i.val)) + A.map Polynomial.C).det

theorem dickson_expansion {K:Type*} [CommRing K] {n:ℕ}(A:Matrix (Fin n) (Fin n) K) :
    dicksonPolynomial A = ∑ S:Finset (Fin n), monomial (powerWeight Sᶜ) (principal A S) := by
  unfold dicksonPolynomial
  rw [diagonal_add_expansion]
  apply sum_congr rfl
  intro S _
  rw [principal_map,Finset.prod_pow_eq_pow_sum, mul_comm, C_mul_X_pow_eq_monomial]
  rfl

#print axioms diagonal_add_expansion
#print axioms dickson_expansion
end
end BinaryTwoClub
