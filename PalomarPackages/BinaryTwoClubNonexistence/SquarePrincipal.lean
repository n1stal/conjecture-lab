module
public import SquareMissing

@[expose] public section
namespace BinaryTwoClub
open Classical Finset Matrix Polynomial
noncomputable section
set_option linter.unusedSectionVars false
variable {K:Type*} [Field K] [CharP K 2]

theorem square_missing_geoms {n e:ℕ}(hle:2*(e+1)≤2^n)
    (A:Matrix (Fin n) (Fin n) K)(S:Finset K)(V:K[X])
    (hS:S.card=2*e+1)(hV:V.Monic)(hVdeg:V.natDegree=e)
    (hd:∀ s,2*s<2^n-1→(dicksonPolynomial A).reverse.coeff (2*s)=((dicksonPolynomial A).reverse.coeff s)^2)
    (hpow:∀r:K,r^(2^n)=r)
    (h:(dicksonPolynomial A)*missingPoly S=(X^(2^n)+X)*V^2) :
    dicksonPolynomial A=∑r∈S,geomClub (2^n) r := by
  have hDer := square_missing_derivative (2^n) e hle (dicksonPolynomial A) (missingPoly S) V hV hVdeg
    (by rw [missingPoly_degree,hS]) hd h
  apply mul_right_cancel₀ (missingPoly_monic S).ne_zero
  rw [h,←hDer,missingPoly_derivative,Finset.mul_sum,Finset.sum_mul]
  apply sum_congr rfl
  intro r hr
  have hfac : missingPoly S=(X+C r)*(∏ a∈S.erase r,(X+C a)) := by
    unfold missingPoly
    exact (Finset.mul_prod_erase _ _ hr).symm
  rw [hfac,←geomClub_mul (2^n) r (hpow r)]
  ring

theorem square_missing_principal {n e:ℕ}(hle:2*(e+1)≤2^n)
    (A:Matrix (Fin n) (Fin n) K)(S:Finset K)(V:K[X])
    (hS:S.card=2*e+1)(hV:V.Monic)(hVdeg:V.natDegree=e)
    (hd:∀ s,2*s<2^n-1→(dicksonPolynomial A).reverse.coeff (2*s)=((dicksonPolynomial A).reverse.coeff s)^2)
    (hpow:∀r:K,r^(2^n)=r)
    (h:(dicksonPolynomial A)*missingPoly S=(X^(2^n)+X)*V^2)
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
  rw [←dickson_coeff A T,square_missing_geoms hle A S V hS hV hVdeg hd hpow h,Polynomial.finsetSum_coeff]
  apply sum_congr rfl
  intro r _
  rw [geomClub_coeff _ _ _ hpos htot,powerWeight_compl,
      show 2^n-1-(2^n-1-powerWeight T)=powerWeight T by omega]

#print axioms square_missing_principal
end
end BinaryTwoClub
