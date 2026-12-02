module
public import ClubCoefficients
public import FivePrincipalBridge
public import MooreProduct
public import Mathlib.Algebra.Polynomial.Reverse

@[expose] public section
namespace BinaryTwoClub
open Matrix Finset Polynomial
open scoped BigOperators
variable {K:Type*}[Field K][CharP K 2]

theorem dickson_natDegree {n:ℕ}(A:Matrix (Fin n) (Fin n) K) :
    (dicksonPolynomial A).natDegree=2^n-1 := by
  apply le_antisymm
  · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (dickson_coeff_high A)
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [dickson_coeff_head A]; exact one_ne_zero

theorem powerWeight_surj {n s:ℕ}(hs:s≤2^n-1) : ∃ S:Finset (Fin n),powerWeight S=s := by
  let f : Finset (Fin n)→Fin (2^n) := fun S=>⟨powerWeight S,by
    have h:=powerWeight_le_total S
    have hp:0<2^n:=pow_pos (by decide) _
    omega⟩
  have hinj : Function.Injective f := fun S T h=>powerWeight_injective n (congrArg Fin.val h)
  have hsurj : Function.Surjective f := by
    exact ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj,by simp [Fintype.card_finset]⟩).surjective
  obtain ⟨S,hS⟩ := hsurj ⟨s,by
    have hp:0<2^n:=pow_pos (by decide) _
    omega⟩
  exact ⟨S,congrArg Fin.val hS⟩

theorem dickson_reverse_coeff_set {n:ℕ}(A:Matrix (Fin n) (Fin n) K)(S:Finset (Fin n)) :
    (dicksonPolynomial A).reverse.coeff (powerWeight S)=principal A S := by
  rw [Polynomial.coeff_reverse,dickson_natDegree,revAt_le (powerWeight_le_total S),←powerWeight_compl]
  exact dickson_coeff A S

theorem principal_frob_rotate {n:ℕ}(A:Matrix (Fin n) (Fin n) K)
    (hF:A.map (frobenius K 2)=A.submatrix (finRotate n) (finRotate n))(S:Finset (Fin n)) :
    principal A (S.map (finRotate n).toEmbedding)=(principal A S)^2 := by
  rw [←principal_restrict A (finRotate n).toEmbedding S]
  change principal (A.submatrix (finRotate n) (finRotate n)) S=(principal A S)^2
  rw [←hF]
  unfold principal
  rw [Matrix.submatrix_map]
  exact ((frobenius K 2).map_det _).symm

theorem powerWeight_rotate_double {n:ℕ}(S:Finset (Fin (n+1)))(h:Fin.last n∉S) :
    powerWeight (S.map (finRotate (n+1)).toEmbedding)=2*powerWeight S := by
  unfold powerWeight
  rw [Finset.sum_map,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hn:i≠Fin.last n := fun hz=>h (hz ▸ hi)
  rw [Equiv.toEmbedding_apply,coe_finRotate_of_ne_last hn,pow_succ,Nat.mul_comm]

theorem dickson_reverse_coeff_double {n:ℕ}(A:Matrix (Fin n) (Fin n) K)
    (hF:A.map (frobenius K 2)=A.submatrix (finRotate n) (finRotate n))(s:ℕ)
    (hs:2*s<2^n-1) :
    (dicksonPolynomial A).reverse.coeff (2*s)=((dicksonPolynomial A).reverse.coeff s)^2 := by
  cases n with
  | zero => simp at hs
  | succ n =>
    obtain ⟨S,hS⟩ := powerWeight_surj (show s≤2^(n+1)-1 by omega)
    have hlast:Fin.last n∉S := by
      intro h
      have hlow:2^n≤powerWeight S := by
        unfold powerWeight
        simpa using (Finset.single_le_sum (f:=fun i:Fin (n+1)=>2^i.val)
          (fun _ _=>Nat.zero_le _) h)
      rw [hS] at hlow
      rw [pow_succ] at hs
      omega
    have hdouble:powerWeight (S.map (finRotate (n+1)).toEmbedding)=2*s := by
      rw [powerWeight_rotate_double S hlast,hS]
    rw [←hdouble,←hS,dickson_reverse_coeff_set,dickson_reverse_coeff_set]
    exact principal_frob_rotate A hF S

#print axioms dickson_reverse_coeff_double
end BinaryTwoClub
