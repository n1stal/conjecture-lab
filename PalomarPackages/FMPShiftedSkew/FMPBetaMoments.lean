module
public import FMPTransform

@[expose] public section
open Polynomial Finset
namespace FMPAlgebra

noncomputable def uniMoment (a:ℕ) : ℚ[X] →ₗ[ℚ] ℚ :=
  Polynomial.lsum (fun k => ((a:ℚ)/(a+k)) • (LinearMap.id : ℚ→ₗ[ℚ] ℚ))

theorem uniMoment_C_X (a k:ℕ)(c:ℚ):
    uniMoment a (C c*X^k)=c*(a:ℚ)/(a+k) := by
  rw [C_mul_X_pow_eq_monomial]
  simp [uniMoment,Polynomial.lsum_apply,Polynomial.sum_monomial_index,mul_comm]
  ring

theorem uniMoment_X (a:ℕ)(P:ℚ[X]) :
    uniMoment a (X*P)=((a:ℚ)/(a+1))*uniMoment (a+1) P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [mul_add,map_add,hp,hq]
  | monomial k c =>
    rw [← C_mul_X_pow_eq_monomial,show X*(C c*X^k)=C c*X^(k+1) by ring,uniMoment_C_X,uniMoment_C_X]
    push_cast
    have h1:(a:ℚ)+1≠0 := by positivity
    have h2:(a:ℚ)+k+1≠0 := by positivity
    field_simp
    ring

theorem uniMoment_difference (a k:ℕ)(ha:0<a):
    uniMoment a (((1:ℚ[X])-X)^k)=
      (a.factorial:ℚ)*(k.factorial:ℚ)/(a+k).factorial := by
  induction k generalizing a with
  | zero =>
    have hf:(a.factorial:ℚ)≠0 := by exact_mod_cast Nat.factorial_ne_zero a
    simpa [pow_zero,ha.ne',Nat.factorial_zero,div_self,hf] using
      uniMoment_C_X a 0 1
  | succ k ih =>
    rw [pow_succ, mul_sub,mul_one, map_sub,mul_comm (((1:ℚ[X])-X)^k) X,
      uniMoment_X,ih a ha,ih (a+1) (by omega)]
    rw [Nat.factorial_succ a,Nat.factorial_succ k,
      show a+(k+1)=a+k+1 by omega,show a+1+k=a+k+1 by omega,Nat.factorial_succ (a+k)]
    have hf:((a+k).factorial:ℚ)≠0 := by exact_mod_cast Nat.factorial_ne_zero (a+k)
    push_cast
    have h1:(a:ℚ)+1≠0 := by positivity
    have h2:(a:ℚ)+k+1≠0 := by positivity
    field_simp
    ring

noncomputable def betaMom (b r k:ℕ):ℚ :=
  ((r+k).choose k:ℚ)*((b+r+1).factorial:ℚ)*(k.factorial:ℚ)/(b+r+1+k).factorial

theorem betaMom_simp (b r k:ℕ):
    betaMom b r k = (((r+k).factorial:ℚ)*((b+r+1).factorial:ℚ))/
      ((r.factorial:ℚ)*((b+r+1+k).factorial:ℚ)) := by
  have h := Nat.choose_mul_factorial_mul_factorial (n:=r+k) (k:=k) (by omega)
  rw [show r+k-k=r by omega] at h
  have hQ : ((r+k).choose k:ℚ)*(k.factorial:ℚ)*(r.factorial:ℚ)=((r+k).factorial:ℚ) := by
    exact_mod_cast h
  unfold betaMom
  rw [← hQ]
  have h1:(r.factorial:ℚ)≠0 := by exact_mod_cast Nat.factorial_ne_zero r
  have h2:((b+r+1+k).factorial:ℚ)≠0 := by exact_mod_cast Nat.factorial_ne_zero (b+r+1+k)
  field_simp

theorem betaMom_zero (b r:ℕ):betaMom b r 0=1 := by
  simp [betaMom,Nat.factorial_ne_zero]

theorem betaMom_step (b r j:ℕ):
    ((b+r+1:ℚ)+(j+1))*betaMom b r (j+1)=
      ((r:ℚ)+(j+1))*betaMom b r j := by
  rw [betaMom_simp,betaMom_simp,show r+(j+1)=r+j+1 by omega,
    show b+r+1+(j+1)=b+r+1+j+1 by omega,Nat.factorial_succ (r+j),Nat.factorial_succ (b+r+1+j)]
  have h1:(r.factorial:ℚ)≠0 := by exact_mod_cast Nat.factorial_ne_zero r
  have h2:((b+r+1+j).factorial:ℚ)≠0 := by exact_mod_cast Nat.factorial_ne_zero (b+r+1+j)
  push_cast
  have h3:(b+r+1+j+1:ℚ)≠0 := by positivity
  field_simp
  ring

theorem chooseP_shift_sum (r d:ℕ)(p:ℤ) :
    chooseP ((d:ℤ)-p) d =
      ∑ j∈Finset.range (d+1),
        C (Ring.choose ((r:ℚ)+d-(p:ℚ)) (d-j)) * chooseP (-(r:ℤ)) j := by
  unfold chooseP
  have h := Ring.add_choose_eq (R:=ℚ[X]) (r:=X+C (-(r:ℚ))) (s:=C ((r:ℚ)+d-(p:ℚ))) d (Commute.all _ _)
  rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  rw [show X+C (((d:ℤ)-p:ℤ):ℚ) = X+C (-(r:ℚ)) + C ((r:ℚ)+d-(p:ℚ)) by push_cast; rw [add_assoc,← map_add]; congr 1; ring]
  rw [h]
  apply sum_congr rfl
  intro j hj
  rw [Ring.map_choose (f:=C)]
  simp only [Int.cast_neg,Int.cast_natCast]
  ring

noncomputable def betaConv (b r d:ℕ)(p:ℤ):ℚ :=
  ∑ j∈Finset.range (d+1), betaMom b r j * signedChoose p (d-j)

theorem normM_transform (b r d:ℕ)(p:ℤ):
    normM b r (chooseP ((d:ℤ)-p) d)=betaConv b r d p := by
  rw [chooseP_shift_sum r d p,normM_sum]
  simp only [normM_C_mul,normM_choose]
  have h := congrArg (uniMoment (b+r+1)) (binomial_transform r d p)
  simp only [map_sum,uniMoment_C_X] at h
  have hh : ∀ k:ℕ, uniMoment (b+r+1) (C (((r+k).choose k:ℚ)*signedChoose p (d-k)) * ((1:ℚ[X])-X)^k) =
      betaMom b r k * signedChoose p (d-k) := by
    intro k
    rw [← smul_eq_C_mul, map_smul,smul_eq_mul,uniMoment_difference _ _ (by omega)]
    unfold betaMom
    ring
  simp only [hh] at h
  unfold betaConv
  rw [← h]
  apply sum_congr rfl
  intro j hj
  push_cast
  ring

#print axioms normM_transform
end FMPAlgebra
