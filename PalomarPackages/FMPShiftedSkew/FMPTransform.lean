module
public import FMPMoment
public import Mathlib.Algebra.Polynomial.BigOperators

@[expose] public section
open Polynomial Finset
namespace FMPAlgebra

noncomputable def signedChoose (p:ℤ)(d:ℕ):ℚ := (-1:ℚ)^d * Ring.choose (p:ℚ) d

theorem choose_neg_nat (r j k:ℕ):
    Ring.choose (-(r:ℚ)-j-1) k = (-1:ℚ)^k * ((r+j+k).choose k:ℚ) := by
  rw [show -(r:ℚ)-j-1 = -((r:ℚ)+j+1) by ring,Ring.choose_neg]
  rw [show (r:ℚ)+j+1+k-1 = ((r+j+k:ℕ):ℚ) by push_cast; ring,Ring.choose_natCast]
  rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℚ, smul_eq_mul, Int.cast_negOnePow_natCast]

theorem signed_choose_conv (r j m:ℕ)(p:ℤ):
    ∑ l∈Finset.range (m+1),
      ((r+j+l).choose l:ℚ) * signedChoose p (m-l) =
      signedChoose (p-(r:ℤ)-j-1) m := by
  unfold signedChoose
  have h := Ring.add_choose_eq (R:=ℚ) (r:=-(r:ℚ)-j-1) (s:=(p:ℚ)) m (Commute.all _ _)
  rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  rw [show ((p-(r:ℤ)-j-1:ℤ):ℚ) = -(r:ℚ)-j-1+(p:ℚ) by push_cast; ring, h,mul_sum]
  apply sum_congr rfl
  intro l hl
  simp only [mem_range] at hl
  rw [choose_neg_nat]
  have hp : (-1:ℚ)^m * (-1:ℚ)^l = (-1:ℚ)^(m-l) := by
    have he:m+l=m-l+2*l := by omega
    rw [←pow_add,he,pow_add,pow_mul]
    norm_num
  calc
    _ = ((-1:ℚ)^m*(-1)^l)*((r+j+l).choose l:ℚ)*Ring.choose (p:ℚ) (m-l) := by rw [hp]; ring
    _ = _ := by ring

theorem signedChoose_negative (r j m:ℕ) (p:ℤ) :
    signedChoose (p-(r:ℤ)-j-1) m =
      Ring.choose ((r:ℚ)+j+m-(p:ℚ)) m := by
  unfold signedChoose
  rw [show ((p-(r:ℤ)-j-1:ℤ):ℚ) = -((r:ℚ)+j+1-(p:ℚ)) by push_cast; ring,Ring.choose_neg]
  rw [show (r:ℚ)+j+1-(p:ℚ)+m-1=(r:ℚ)+j+m-(p:ℚ) by ring]
  rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℚ, smul_eq_mul, Int.cast_negOnePow_natCast, ← mul_assoc, ← pow_add]
  rw [show m+m=2*m by omega,pow_mul]
  norm_num

theorem coeff_one_sub_X_pow (k j:ℕ)(hj:j≤k):
    (((1:ℚ[X])-X)^k).coeff j = (-1:ℚ)^j*(k.choose j:ℚ) := by
  rw [show (1:ℚ[X])-X = C (-1)*(X+C (-1)) by simp; ring,
    mul_pow,← C_pow,coeff_C_mul,coeff_X_add_C_pow]
  rw [← mul_assoc,← pow_add,show k+(k-j)=j+2*(k-j) by omega,pow_add,pow_mul]
  norm_num

theorem binomial_transform (r d:ℕ)(p:ℤ):
    (∑ j∈Finset.range (d+1), C ((-1:ℚ)^j * ((r+j).choose j:ℚ) *
      Ring.choose ((r:ℚ)+d-(p:ℚ)) (d-j)) * X^j) =
    ∑ k∈Finset.range (d+1), C (((r+k).choose k:ℚ)*signedChoose p (d-k)) *
      ((1:ℚ[X])-X)^k := by
  ext j
  simp only [finsetSum_coeff,coeff_C_mul,coeff_X_pow]
  by_cases hj:j≤d
  · rw [sum_eq_single j
      (fun k hk hkj => by simp [hkj.symm]) (fun hjN => (hjN (mem_range.mpr (by omega))).elim)]
    simp only [ite_true, mul_one]
    have he : ∀ k∈Finset.range (d+1), k<j →
        ((r+k).choose k:ℚ)*signedChoose p (d-k)*(((1:ℚ[X])-X)^k).coeff j=0 := by
      intro k hk hkj
      rw [coeff_eq_zero_of_natDegree_lt]
      · ring
      · calc
          (((1:ℚ[X])-X)^k).natDegree ≤ k * ((1:ℚ[X])-X).natDegree := natDegree_pow_le
          _ = k := by simp [natDegree_sub_eq_right_of_natDegree_lt]
          _ < j := hkj
    rw [← sum_subset (show Icc j d ⊆ Finset.range (d+1) by intro k hk; simp only [mem_Icc,mem_range] at *; omega)
      (fun k hk hn => he k hk (by simp only [mem_Icc,mem_range] at *; omega))]
    rw [show Icc j d = (Finset.range (d-j+1)).image (fun l=>j+l) by
      ext k
      simp only [mem_Icc,mem_image,mem_range]
      constructor
      · intro h; exact ⟨k-j,by omega,by omega⟩
      · rintro ⟨l,hl,rfl⟩; omega]
    rw [sum_image (by intro a _ b _ hab; dsimp at hab; omega)]
    conv_rhs =>
      enter [2,l]
      rw [coeff_one_sub_X_pow (j+l) j (by omega)]
    have hfactor : ∀ l∈Finset.range (d-j+1),
        ((r+(j+l)).choose (j+l):ℚ)*signedChoose p (d-(j+l))*
          ((-1:ℚ)^j*((j+l).choose j:ℚ)) =
        ((-1:ℚ)^j*((r+j).choose j:ℚ))*
          (((r+j+l).choose l:ℚ)*signedChoose p ((d-j)-l)) := by
      intro l hl
      have hNat : (r+(j+l)).choose (j+l) * (j+l).choose j =
          (r+j).choose j * (r+j+l).choose l := by
        have h5 := Nat.choose_mul (n:=r+j+l) (k:=j+l) (s:=l) (by omega)
        rw [show r+j+l-l=r+j by omega,show j+l-l=j by omega] at h5
        rw [show r+(j+l)=r+j+l by omega, Nat.choose_symm_add (a:=j) (b:=l),h5,mul_comm]
      have hCast:((r+(j+l)).choose (j+l):ℚ)*((j+l).choose j:ℚ)=
        ((r+j).choose j:ℚ)*((r+j+l).choose l:ℚ) := by exact_mod_cast hNat
      rw [show d-(j+l)=d-j-l by omega]
      calc
        _ = (((r+(j+l)).choose (j+l):ℚ)*((j+l).choose j:ℚ)) *((-1:ℚ)^j * signedChoose p (d-j-l)) := by ring
        _ = _ := by rw [hCast]; ring
    rw [sum_congr rfl hfactor,← mul_sum,signed_choose_conv]
    rw [signedChoose_negative]
    rw [show (r:ℚ)+j+(d-j:ℕ)-(p:ℚ) = (r:ℚ)+d-(p:ℚ) by push_cast [Nat.cast_sub hj]; ring]
  · have hd : d<j := by omega
    rw [sum_eq_zero]
    · symm
      apply sum_eq_zero
      intro k hk
      rw [coeff_eq_zero_of_natDegree_lt]
      · ring
      · calc
          (((1:ℚ[X])-X)^k).natDegree ≤ k * ((1:ℚ[X])-X).natDegree := natDegree_pow_le
          _ = k := by simp [natDegree_sub_eq_right_of_natDegree_lt]
          _ < j := by simp only [mem_range] at hk; omega
    · intro k hk
      simp only [mem_range] at hk
      have hne:j≠k := by omega
      simp [hne]

#print axioms binomial_transform
end FMPAlgebra
