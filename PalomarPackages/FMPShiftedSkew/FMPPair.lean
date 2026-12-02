module
public import FMPBetaMoments

@[expose] public section
open Polynomial Finset
namespace FMPAlgebra

theorem signedChoose_zero (p:ℤ):signedChoose p 0=1 := by simp [signedChoose]

theorem signedChoose_step (p:ℤ)(j:ℕ):
    (j+1:ℚ)*signedChoose p (j+1)=((j:ℚ)-(p:ℚ))*signedChoose p j := by
  have h := Ring.choose_smul_choose (p:ℚ) (show j≤j+1 by omega)
  rw [Nat.choose_succ_self_right,nsmul_eq_mul,Nat.add_sub_cancel_left,Ring.choose_one_right] at h
  unfold signedChoose
  rw [pow_succ]
  push_cast at h
  calc
    _ = -((-1:ℚ)^j*((j:ℚ)+1)*Ring.choose (p:ℚ) (j+1)) := by ring
    _ = -((-1:ℚ)^j*(Ring.choose (p:ℚ) j*((p:ℚ)-j))) := by rw [mul_assoc,h]
    _ = _ := by ring

theorem signedChoose_pascal (p:ℤ)(j:ℕ):
    signedChoose (p+1) (j+1)=signedChoose p (j+1)-signedChoose p j := by
  unfold signedChoose
  push_cast
  rw [Ring.choose_succ_succ,pow_succ]
  ring

theorem betaConv_pascal (b r d:ℕ)(p:ℤ):
    betaConv b r (d+1) (p+1)=betaConv b r (d+1) p-betaConv b r d p := by
  unfold betaConv
  rw [sum_range_succ,sum_range_succ (fun j=>betaMom b r j*signedChoose p (d+1-j))]
  simp only [Nat.sub_self,signedChoose_zero,mul_one]
  have he : ∀ j∈Finset.range (d+1), signedChoose (p+1) (d+1-j)=
      signedChoose p (d+1-j)-signedChoose p (d-j) := by
    intro j hj
    have hj' := mem_range.mp hj
    rw [show d+1-j=d-j+1 by omega,signedChoose_pascal]
  have hs : ∑ j∈Finset.range (d+1), betaMom b r j*signedChoose (p+1) (d+1-j) =
      ∑ j∈Finset.range (d+1), betaMom b r j*signedChoose p (d+1-j)-
      ∑ j∈Finset.range (d+1), betaMom b r j*signedChoose p (d-j) := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro j hj
    rw [he j hj,mul_sub]
  rw [hs]
  ring

theorem betaConv_recurrence (b r d:ℕ)(p:ℤ):
    ((b+r+1:ℚ)+d+1)*betaConv b r (d+1) p =
    ((r:ℚ)-(p:ℚ)+d+1)*betaConv b r d p + (b+r+1:ℚ)*signedChoose p (d+1) := by
  unfold betaConv
  rw [mul_sum]
  have he : ∀ j∈Finset.range (d+2), ((b+r+1:ℚ)+d+1)*
      (betaMom b r j*signedChoose p (d+1-j)) =
      (((b+r+1:ℚ)+j)*betaMom b r j)*signedChoose p (d+1-j) +
      betaMom b r j*((d+1-j:ℕ):ℚ)*signedChoose p (d+1-j) := by
    intro j hj
    have hj' := mem_range.mp hj
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [sum_congr rfl he,sum_add_distrib]
  have h1 : ∑j∈Finset.range (d+2), (((b+r+1:ℚ)+j)*betaMom b r j)*signedChoose p (d+1-j) =
      (b+r+1:ℚ)*signedChoose p (d+1) +
      ∑j∈Finset.range (d+1), (((r:ℚ)+(j+1))*betaMom b r j)*signedChoose p (d-j) := by
    rw [sum_range_succ']
    simp only [Nat.cast_zero,add_zero,betaMom_zero,mul_one,Nat.sub_zero,Nat.cast_succ]
    rw [← add_comm]
    congr 1
    apply sum_congr rfl
    intro j hj
    rw [betaMom_step]
    congr 1
    congr 1
    omega
  have h2 : ∑j∈Finset.range (d+2), betaMom b r j*((d+1-j:ℕ):ℚ)*signedChoose p (d+1-j) =
      ∑j∈Finset.range (d+1), betaMom b r j*(((d-j:ℕ):ℚ)-(p:ℚ))*signedChoose p (d-j) := by
    rw [sum_range_succ]
    simp only [Nat.sub_self,Nat.cast_zero,mul_zero,zero_mul,add_zero]
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    rw [show d+1-j=d-j+1 by omega,Nat.cast_succ,mul_assoc,signedChoose_step]
    ring
  rw [h1,h2,add_assoc,add_comm ((b+r+1:ℚ)*signedChoose p (d+1)),← sum_add_distrib,mul_sum]
  congr 1
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  rw [Nat.cast_sub (by omega)]
  ring

theorem normM_one (b r:ℕ): normM b r 1=1 := by
  simp [normM,mul_one,f0_lin_ne]

theorem normM_C (b r:ℕ)(c:ℚ):normM b r (C c)=c := by
  rw [← mul_one (C c),normM_C_mul,normM_one,mul_one]

noncomputable def rowF (r i d:ℕ):ℚ[X] := chooseP ((d:ℤ)+i-r-1) (d-1)
noncomputable def rowG (r i d:ℕ):ℚ[X] := chooseP ((d:ℤ)+i-r-1) d

theorem rowG_relation (r i d:ℕ)(hd:0<d):
    C (d:ℚ)*rowG r i d = rowF r i d*(X+C ((((i:ℤ)-r:ℤ)):ℚ)) := by
  unfold rowG rowF
  have h := chooseP_step ((d:ℤ)+i-r-1) (d-1)
  rw [show d-1+1=d by omega] at h
  convert h using 2
  congr 1
  push_cast [Nat.cast_sub (show 1≤d by omega)]
  ring

theorem rowG_zero (r i d:ℕ):
    (rowG r i d).eval 0 = signedChoose ((r:ℤ)-i) d := by
  rw [rowG,chooseP_eval]
  have h := signedChoose_negative 0 0 d (((r:ℤ)-i)+1)
  convert h.symm using 1
  · congr 1
    push_cast
    ring
  · congr 1
    push_cast
    ring

theorem normM_rowG (b r i d:ℕ):
    normM b r (rowG r i d)=betaConv b r d ((r:ℤ)-i+1) := by
  unfold rowG
  rw [show (d:ℤ)+i-r-1=(d:ℤ)-((r:ℤ)-i+1) by ring,normM_transform]

theorem normM_rowF (b r i d:ℕ)(hd:0<d):
    normM b r (rowF r i d)=betaConv b r (d-1) ((r:ℤ)-i) := by
  unfold rowF
  rw [show (d:ℤ)+i-r-1=((d-1:ℕ):ℤ)-((r:ℤ)-i) by push_cast [Nat.cast_sub (show 1≤d by omega)]; ring,
    normM_transform]

theorem normalized_pair (b r i d:ℕ)(hd:0<d):
    normM b r (rowG r i d-C ((rowG r i d).eval 0)-
      C (1/(b+r+1:ℚ))*(X-C (r:ℚ))*rowF r i d) =
      2*betaConv b r d ((r:ℤ)-i)-betaConv b r (d-1) ((r:ℤ)-i)-
        2*signedChoose ((r:ℤ)-i) d := by
  have hRel : (X-C (r:ℚ))*rowF r i d =
      C (d:ℚ)*rowG r i d-C (i:ℚ)*rowF r i d := by
    rw [rowG_relation r i d hd]
    push_cast
    rw [map_sub]
    ring
  rw [mul_assoc,hRel,normM_sub,normM_sub,normM_C,normM_C_mul,normM_sub,normM_C_mul,
    normM_C_mul,rowG_zero,normM_rowG,normM_rowF b r i d hd]
  have hp := betaConv_pascal b r (d-1) ((r:ℤ)-i)
  have hr := betaConv_recurrence b r (d-1) ((r:ℤ)-i)
  rw [show d-1+1=d by omega] at hp hr
  rw [hp]
  push_cast [Nat.cast_sub (show 1≤d by omega)] at hr
  have hPos:(b+r+1:ℚ)≠0 := by positivity
  field_simp
  nlinarith

#print axioms normalized_pair
end FMPAlgebra
