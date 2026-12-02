module
public import EvenCoefficients
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Algebra.Polynomial.Derivative

@[expose] public section
namespace BinaryTwoClub
open Classical Finset Polynomial
noncomputable section
set_option linter.unusedSectionVars false
variable {K:Type*} [Field K] [CharP K 2]

theorem reverse_big_agree_one (N:ℕ)(hN:1<N) : Agree (N-1) ((X^N+X:K[X]).reverse) 1 := by
  have hdeg:(X^N+X:K[X]).natDegree=N := by
    rw [natDegree_add_eq_left_of_natDegree_lt (by simpa [natDegree_X_pow] using hN),natDegree_X_pow]
  intro i hi
  rw [coeff_reverse,hdeg,revAt_le (by omega),coeff_add,coeff_X_pow,coeff_X,coeff_one]
  by_cases h:i=0
  · subst i
    simp [show 1≠N by omega]
  · simp [h,show N-i≠N by omega,show 1≠N-i by omega]

theorem reverse_square (P:K[X]) : (P^2).reverse=P.reverse^2 := by
  simp only [pow_two,reverse_mul_of_domain]

theorem normalized_missing_derivative (N e:ℕ)(hN:2*(e+1)≤N)
    (D F:K[X])(w:K)(hF:F.natDegree=2*e+1)
    (hd:∀ s,2*s<N-1→D.reverse.coeff (2*s)=(D.reverse.coeff s)^2)
    (h:D*F=(X^N+X)*(X+C w)^(2*e)) :
    F.derivative=(X+C w)^(2*e) := by
  let V:K[X]:=(X+C w)^e
  let H:K[X]:=V^2
  let J:K[X]:=V.reverse.map (frobenius K 2)
  have hH:H=(X+C w)^(2*e) := by dsimp [H,V]; rw [←pow_mul,mul_comm e 2]
  have hVmonic:V.Monic := (monic_X_add_C w).pow e
  have hHdeg:H.natDegree=2*e := by rw [hH,natDegree_pow,natDegree_X_add_C,mul_one]
  have hrevH:H.reverse=expand K 2 J := by rw [show H=V^2 from rfl,reverse_square,square_expand]
  have hJ0:J.coeff 0=1 := by simp [J,hVmonic.leadingCoeff]
  have heq:D.reverse*F.reverse=(X^N+X:K[X]).reverse*H.reverse := by
    rw [←reverse_mul_of_domain,←reverse_mul_of_domain,hH,h]
  have hag:Agree (N-1) (D.reverse*F.reverse) (expand K 2 J) := by
    rw [heq,hrevH]
    have ha:=agree_mul (reverse_big_agree_one (K:=K) N (by omega)) (agree_refl (N-1) (expand K 2 J))
    simpa only [one_mul] using ha
  have hE := even_coeff_extract (N-1) (e+1) D.reverse F.reverse J (by omega) hJ0 hag (fun s hs=>hd s (by omega))
  have heven (s:ℕ)(hs:s<e+1) : F.reverse.coeff (2*s)=H.reverse.coeff (2*s) := by
    have hh:=hE s hs
    rw [coeff_contract (by decide),mul_comm s 2] at hh
    rw [hrevH,mul_comm 2 s,coeff_expand_mul (by decide : 0<(2:ℕ))]
    simpa only [mul_comm] using hh
  rw [←hH]
  ext j
  rw [coeff_derivative]
  by_cases hj:j≤2*e
  · by_cases hEven:2∣j
    · obtain ⟨r,hr⟩:=hEven
      have hs : e-r<e+1 := by omega
      have hh:=heven (e-r) hs
      rw [coeff_reverse,coeff_reverse,hF,hHdeg,revAt_le (by omega),revAt_le (by omega)] at hh
      have hIdx1:2*e+1-2*(e-r)=j+1 := by omega
      have hIdx2:2*e-2*(e-r)=j := by omega
      rw [hIdx1,hIdx2] at hh
      have hz : (j:K)=0 := (CharP.cast_eq_zero_iff K 2 _).mpr ⟨r,hr⟩
      rw [hz,zero_add,mul_one,hh]
    · have hjcast : ((j+1:ℕ):K)=0 := (CharP.cast_eq_zero_iff K 2 _).mpr (by omega)
      rw [Nat.cast_add,Nat.cast_one] at hjcast
      rw [hjcast,mul_zero]
      have h0:H.coeff j=0 := by
        rw [show H=V^2 from rfl,square_expand,coeff_expand (by decide : 0<(2:ℕ)),ite_eq_right hEven]
      exact h0.symm
  · rw [coeff_eq_zero_of_natDegree_lt (show F.natDegree<j+1 by rw [hF];omega),zero_mul,
      coeff_eq_zero_of_natDegree_lt (show H.natDegree<j by rw [hHdeg];omega)]

#print axioms normalized_missing_derivative
end
end BinaryTwoClub
