module
public import FMPBetaIntegral
public import FMPKernel

@[expose] public section
open Polynomial Finset
namespace FMPAlgebra

noncomputable def rowPolynomial (p:ℤ)(d:ℕ):ℚ[X] :=
  ∑j∈Finset.range (d+1), C (signedChoose p (d-j))*X^j

theorem rowPolynomial_succ (p:ℤ)(d:ℕ):
    rowPolynomial p (d+1)=C (signedChoose p (d+1))+X*rowPolynomial p d := by
  unfold rowPolynomial
  rw [sum_range_succ',mul_sum]
  simp only [Nat.sub_zero,pow_zero,mul_one]
  rw [add_comm]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [show d+1-(j+1)=d-j by omega,pow_succ]
  ring

theorem betaMean_rowPolynomial (b r d:ℕ)(p:ℤ):
    betaMean b r (rowPolynomial p d)=betaConv b r d p := by
  unfold rowPolynomial betaConv
  rw [map_sum]
  simp_rw [betaMean_C_X,mul_comm (signedChoose p _)]

theorem betaMean_one (b r:ℕ):betaMean b r 1=1 := by
  simpa [betaMom_zero] using betaMean_C_X b r 0 1

theorem betaMean_C (b r:ℕ)(c:ℚ):betaMean b r (C c)=c := by
  simpa [betaMom_zero] using betaMean_C_X b r 0 c

theorem betaMean_C_mul (b r:ℕ)(c:ℚ)(P:ℚ[X]):
    betaMean b r (C c*P)=c*betaMean b r P := by
  rw [← smul_eq_C_mul,map_smul,smul_eq_mul]

noncomputable def pairLin (b r i d:ℕ):ℚ :=
  linSum (f0 b r * sumPoly (rowF r i d)-rowF r i d*sumPoly (f0 b r))

theorem rowF_zero (b r:ℕ):rowF r 0 (b+r+1)=f0 b r := by
  unfold rowF f0
  push_cast
  congr 1
  ring

theorem sumPoly_rowF (r i d:ℕ)(hd:0<d):
    sumPoly (rowF r i d)=rowG r i d-C ((rowG r i d).eval 0) := by
  unfold rowF rowG
  rw [sumPoly_chooseP,show d-1+1=d by omega]

theorem rowG_at_zero (b r:ℕ):(rowG r 0 (b+r+1)).eval 0=0 := by
  rw [rowG_zero]
  simp only [Nat.cast_zero,sub_zero,signedChoose,Int.cast_natCast,Ring.choose_natCast]
  rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,mul_zero]

theorem sumPoly_f0 (b r:ℕ):
    sumPoly (f0 b r)=C (1/(b+r+1:ℚ))*(X-C (r:ℚ))*f0 b r := by
  rw [← rowF_zero b r,sumPoly_rowF _ _ _ (by omega),rowG_at_zero,map_zero,sub_zero]
  have h := rowG_relation r 0 (b+r+1) (by omega)
  push_cast at h
  simp only [zero_sub,map_neg,← sub_eq_add_neg] at h
  have hn:(b+r+1:ℚ)≠0 := by positivity
  have hh : C (b+r+1:ℚ)*C (1/(b+r+1:ℚ))=1 := by
    rw [←map_mul]
    simp [hn]
  apply mul_left_cancel₀ (show C (b+r+1:ℚ)≠0 from C_ne_zero.mpr hn)
  rw [h,← mul_assoc,←mul_assoc,hh,one_mul]
  ring

theorem pairLin_div (b r i d:ℕ)(hd:0<d):
    pairLin b r i d / linSum (f0 b r) =
      betaMean b r ((C 2*X-1)*rowPolynomial ((r:ℤ)-i) (d-1)) := by
  unfold pairLin
  rw [sumPoly_rowF _ _ _ hd,sumPoly_f0]
  rw [show f0 b r*(rowG r i d-C ((rowG r i d).eval 0))-
      rowF r i d*(C (1/(b+r+1:ℚ))*(X-C (r:ℚ))*f0 b r) =
      f0 b r*(rowG r i d-C ((rowG r i d).eval 0)-
        C (1/(b+r+1:ℚ))*(X-C (r:ℚ))*rowF r i d) by ring]
  change normM b r _ = _
  rw [normalized_pair b r i d hd]
  have he : (C 2*X-1)*rowPolynomial ((r:ℤ)-i) (d-1) =
      C 2*rowPolynomial ((r:ℤ)-i) d-rowPolynomial ((r:ℤ)-i) (d-1)-
        C (2*signedChoose ((r:ℤ)-i) d) := by
    nth_rw 2 [← Nat.sub_add_cancel (show 1≤d by omega)]
    rw [rowPolynomial_succ]
    rw [show d-1+1=d by omega,map_mul]
    ring
  rw [he,map_sub,map_sub,betaMean_C_mul,betaMean_C,betaMean_rowPolynomial,betaMean_rowPolynomial]

noncomputable def inversePolynomial (L:ℕ→ℕ)(r n:ℕ)(R:ℕ→ℚ):ℚ[X] :=
  ∑i∈Ico 1 n,C (R i)*rowPolynomial ((r:ℤ)-i) (L i-1)

theorem normalized_linear (L:ℕ→ℕ)(b r n:ℕ)(R:ℕ→ℚ)
    (hL:∀i∈Ico 1 n,0<L i):
    (linSum (f0 b r)+∑i∈Ico 1 n,R i*pairLin b r i (L i))/linSum (f0 b r) =
      betaMean b r (1+(C 2*X-1)*inversePolynomial L r n R) := by
  rw [add_div,div_self (f0_lin_ne b r),sum_div,map_add,betaMean_one,inversePolynomial,mul_sum,map_sum]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [show (C 2*X-1)*(C (R i)*rowPolynomial ((r:ℤ)-i) (L i-1))=
    C (R i)*((C 2*X-1)*rowPolynomial ((r:ℤ)-i) (L i-1)) by ring,
    betaMean_C_mul,mul_div_assoc,pairLin_div b r i (L i) (hL i hi)]

#print axioms normalized_linear
end FMPAlgebra
