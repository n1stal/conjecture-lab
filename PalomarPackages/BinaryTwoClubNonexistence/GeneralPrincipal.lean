module
public import ClubDerivative
public import ClubPrincipal
public import Mathlib.Algebra.Polynomial.BigOperators

@[expose] public section
namespace BinaryTwoClub
open Classical Finset Matrix Polynomial
noncomputable section
set_option linter.unusedSectionVars false
variable {K:Type*} [Field K] [CharP K 2]

def missingPoly (S:Finset K) : K[X] := ∏ r∈S,(X+C r)

theorem missingPoly_monic (S:Finset K) : (missingPoly S).Monic := by
  unfold missingPoly
  exact monic_prod_of_monic _ _ (fun r _=>monic_X_add_C r)

theorem missingPoly_degree (S:Finset K) : (missingPoly S).natDegree=S.card := by
  unfold missingPoly
  rw [natDegree_prod_of_monic S (fun r=>X+C r) (fun r _=>monic_X_add_C r)]
  simp

theorem missingPoly_derivative (S:Finset K) :
    (missingPoly S).derivative=∑ r∈S,∏ a∈S.erase r,(X+C a) := by
  unfold missingPoly
  rw [derivative_prod_finset]
  simp

theorem general_club_polynomial_geoms {n k:ℕ}(hk:2≤k)(hn:2^k+2≤n)
    (A:Matrix (Fin n) (Fin n) K)(S:Finset K)(w:K)
    (hS:S.card=2^k-1)
    (hd:∀ s,2*s<2^n-1→(dicksonPolynomial A).reverse.coeff (2*s)=((dicksonPolynomial A).reverse.coeff s)^2)
    (hpow:∀r:K,r^(2^n)=r)
    (h:(dicksonPolynomial A)*missingPoly S=(X^(2^n)+X)*(X+C w)^(2^k-2)) :
    dicksonPolynomial A=∑r∈S,geomClub (2^n) r := by
  let e:=2^(k-1)-1
  have hp:2^k=2*2^(k-1) := by
    rw [show k=(k-1)+1 by omega,pow_succ']; congr 1
  have hpos:0<2^(k-1) := pow_pos (by decide) _
  have he:2*e+1=2^k-1 := by dsimp [e]; omega
  have he' : 2*e=2^k-2 := by omega
  have hle:2*(e+1)≤2^n := by
    have hkn:k≤n:=by
      have hp2:k≤2^k:=Nat.le_of_lt (Nat.lt_two_pow_self (n:=k))
      omega
    have hpn:2^k≤2^n:=Nat.pow_le_pow_right (by decide) hkn
    omega
  have hDer := normalized_missing_derivative (2^n) e hle (dicksonPolynomial A) (missingPoly S) w
    (by rw [missingPoly_degree,hS,he]) hd (by rwa [he'])
  rw [he'] at hDer
  apply mul_right_cancel₀ (missingPoly_monic S).ne_zero
  rw [h,←hDer,missingPoly_derivative,Finset.mul_sum,Finset.sum_mul]
  apply sum_congr rfl
  intro r hr
  have hfac : missingPoly S=(X+C r)*(∏ a∈S.erase r,(X+C a)) := by
    unfold missingPoly
    exact (Finset.mul_prod_erase _ _ hr).symm
  rw [hfac,←geomClub_mul (2^n) r (hpow r)]
  ring

theorem general_club_principal {n k:ℕ}(hk:2≤k)(hn:2^k+2≤n)
    (A:Matrix (Fin n) (Fin n) K)(S:Finset K)(w:K)
    (hS:S.card=2^k-1)
    (hd:∀ s,2*s<2^n-1→(dicksonPolynomial A).reverse.coeff (2*s)=((dicksonPolynomial A).reverse.coeff s)^2)
    (hpow:∀r:K,r^(2^n)=r)
    (h:(dicksonPolynomial A)*missingPoly S=(X^(2^n)+X)*(X+C w)^(2^k-2))
    (T:Finset (Fin n))(hT:T≠univ):
    principal A T=∑r∈S,r^(powerWeight T) := by
  have hpos:0<powerWeight Tᶜ:=by
    have hne:Tᶜ.Nonempty:=by
      rw [nonempty_iff_ne_empty]; intro hc; exact hT (by simpa using congrArg Compl.compl hc)
    obtain ⟨i,hi⟩:=hne
    unfold powerWeight
    have hh : 2^i.val≤∑j∈Tᶜ,2^j.val:=single_le_sum (f:=fun j : Fin n=>2^j.val) (fun _ _=>Nat.zero_le _) hi
    exact lt_of_lt_of_le (pow_pos (by decide : 0 < (2:ℕ)) i.val) hh
  have htot:=powerWeight_le_total Tᶜ
  have hTw:=powerWeight_le_total T
  rw [←dickson_coeff A T,general_club_polynomial_geoms hk hn A S w hS hd hpow h,Polynomial.finsetSum_coeff]
  apply sum_congr rfl
  intro r _
  rw [geomClub_coeff _ _ _ hpos htot,powerWeight_compl,
      show 2^n-1-(2^n-1-powerWeight T)=powerWeight T by omega]

#print axioms general_club_principal
end
end BinaryTwoClub
