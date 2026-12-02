module
public import FMPFreePoly

@[expose] public section
open Finset Polynomial FMP FMPAlgebra
namespace FMPInverse
noncomputable section
open scoped Classical

theorem inverse_poly_split (L M:ℕ→ℕ)(r n:ℕ):
    (∑ i:Fin (n-1),C (Rvector (uL L) (mM M r) (L 0+1) r (n-1) i)*
      rowPolynomial ((r:ℤ)-i.val-1) (L (i.val+1)-1)) =
      freePolynomial L M r n + fixedPolynomial L M r n := by
  unfold freePolynomial fixedPolynomial
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  by_cases h:r ≤ i.val
  · simp [h,not_lt.mpr h]
  · simp [h,lt_of_not_ge h]

theorem normalized_linear_fin (L:ℕ→ℕ)(b r n:ℕ)(R:Fin (n-1) → ℚ)
    (hL:∀i<n,0<L i):
    (linSum (f0 b r)+∑i:Fin (n-1),R i*pairLin b r (i.val+1) (L (i.val+1)))/
      linSum (f0 b r) =
      betaMean b r (1+(C 2*X-1)*(∑i:Fin (n-1),C (R i)*
        rowPolynomial ((r:ℤ)-i.val-1) (L (i.val+1)-1))) := by
  rw [add_div,div_self (f0_lin_ne b r),sum_div,map_add,betaMean_one,mul_sum,map_sum]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [show (C 2*X-1)*(C (R i)*rowPolynomial ((r:ℤ)-i.val-1) (L (i.val+1)-1))=
    C (R i)*((C 2*X-1)*rowPolynomial ((r:ℤ)-i.val-1) (L (i.val+1)-1)) by ring,
    betaMean_C_mul,mul_div_assoc,pairLin_div b r (i.val+1) (L (i.val+1))
      (hL _ (by have:=i.isLt;omega))]
  push_cast
  ring_nf

theorem signed_f0_pos (b r:ℕ):
    0<(-1:ℚ)^r*linSum (f0 b r) := by
  unfold f0
  rw [linSum_choose_root]
  have hsq:=sign_square r
  have he : (-1:ℚ)^r*((-1)^r*(b.factorial:ℚ)*(r.factorial:ℚ)/(b+r+1).factorial) =
      (b.factorial:ℚ)*(r.factorial:ℚ)/(b+r+1).factorial := by
    rw [←mul_div_assoc,←mul_assoc,←mul_assoc,hsq,one_mul]
  rw [he]
  positivity

theorem analytic_linear_nonneg (L M:ℕ→ℕ)(b r n:ℕ)(hL:Antitone L)
    (hn:r+2≤n)(hpos:∀i<n,0<L i)
    (hFixed:∀x:ℝ, realEval (fixedPolynomial L M r n) x = -fixedTail L M r n x):
    0≤(-1:ℚ)^r*(linSum (f0 b r)+
      ∑i:Fin (n-1),Rvector (uL L) (mM M r) (L 0+1) r (n-1) i*
        pairLin b r (i.val+1) (L (i.val+1))) := by
  let R:=Rvector (uL L) (mM M r) (L 0+1) r (n-1)
  let P:= (1+(C 2*X-1)*(freePolynomial L M r n+fixedPolynomial L M r n):ℚ[X])
  have hk:0≤betaMean b r P:=by
    apply betaMean_nonneg
    intro x hx hx'
    unfold P
    simp only [realEval_add,realEval_one,realEval_sub,realEval_mul,realEval_C,realEval_X]
    norm_num
    rw [freePolynomial_eval L M r n hL hn hpos x,hFixed x]
    change 0≤1+(2*x-1)*(freeTail L r n x+ -fixedTail L M r n x)
    rw [←sub_eq_add_neg]
    exact betaKernel_nonneg L M hL r n x hx hx'
  have hEq:=normalized_linear_fin L b r n R hpos
  rw [show (∑i:Fin (n-1),C (R i)*rowPolynomial ((r:ℤ)-i.val-1) (L (i.val+1)-1)) =
      freePolynomial L M r n+fixedPolynomial L M r n from inverse_poly_split L M r n] at hEq
  change (linSum (f0 b r)+∑i:Fin (n-1),R i*pairLin b r (i.val+1) (L (i.val+1)))/linSum (f0 b r)=betaMean b r P at hEq
  have hlin:= (div_eq_iff (f0_lin_ne b r)).mp hEq
  change 0≤(-1:ℚ)^r*(linSum (f0 b r)+∑i:Fin (n-1),R i*pairLin b r (i.val+1) (L (i.val+1)))
  rw [hlin]
  calc
    _ ≤ betaMean b r P*((-1:ℚ)^r*linSum (f0 b r)) := mul_nonneg hk (signed_f0_pos b r).le
    _ = _ := by ring

#print axioms analytic_linear_nonneg
end
end FMPInverse
