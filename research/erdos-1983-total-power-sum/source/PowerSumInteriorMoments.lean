module
public import PowerSumCongruence
public import PowerSumInteriorPolyBase
public import PowerSumNewton

@[expose] public section
noncomputable section
namespace Erdos1983PowerSum
open Polynomial Finset
open scoped BigOperators Classical

/-- The sharp correction changes exactly one of the first n power sums.
This finite Newton proof avoids using an infinite formal logarithm. -/
theorem corrected_powerSums {n m : ℕ} {q : ℝ} (hmn : 2*m<n)
    (z : Fin n→ℂ) (hz : recipPolynomial z=correctedPoly n m q) :
    ∀ j<n, powerSum z (j+1)=(n:ℂ)*(q:ℂ)^(j+1)+
      if j+1=n-m then ((n-m:ℕ):ℂ)*(((ratioAtOne n m q)⁻¹:ℝ):ℂ) else 0 := by
  let k := n-m
  let c : ℂ := ((ratioAtOne n m q)⁻¹:ℝ)
  let Q := binomBase n q
  let Qm := binomTrunc n m q
  let P := recipPolynomial z
  let U : ℂ[X] := 1-C c*X^k
  let v : Fin n→ℂ := fun _=>(q:ℂ)
  let D := sumDerivative v
  let E : ℂ[X] := C ((k:ℂ)*c)*X^(k-1)
  have hk : 0<k := by dsimp [k]; omega
  have hk2 : n≤k-1+k := by dsimp [k]; omega
  have hmn' : m≤n := by omega
  have hN : m+1+k=n+1 := by dsimp [k]; omega
  have hQ : recipPolynomial v=Q := by
    simp [recipPolynomial,v,Q,binomBase]
  have hTr : LowEq (m+1) Qm Q := by
    intro j hj
    exact binomTrunc_coeff_eq_base (by omega) hmn'
  have hshift := hTr.shift (k:=k)
  rw [hN] at hshift
  have hsub := (LowEq.refl (n+1) Q).sub ((LowEq.refl (n+1) (C c)).mul hshift)
  have hP : P=Q-C c*(X^k*Qm) := by
    change recipPolynomial z=Q-C c*(X^k*Qm)
    rw [hz]
    unfold correctedPoly Q Qm c k
    rw [←Complex.ofReal_inv]
    ring
  have hUQ : U*Q=Q-C c*(X^k*Q) := by unfold U; ring
  have hPlow : LowEq (n+1) P (U*Q) := by rw [hP,hUQ]; exact hsub
  have hDbase : LowEq n (Q.derivative+D*Q) 0 := by
    intro j hj
    rw [←hQ,coeff_zero]
    exact newton_remainder_low v j hj
  have hUder : U.derivative = -E := by
    unfold U E
    rw [derivative_sub,derivative_one,derivative_C_mul,derivative_X_pow,
      zero_sub,←mul_assoc,←C_mul]
    ring
  have hUE : U.derivative+E*U = -(C ((k:ℂ)*c)*C c)*(X^(k-1)*X^k) := by
    rw [hUder]
    unfold E U
    ring
  have hUEzero : LowEq n (U.derivative+E*U) 0 := by
    rw [hUE,←pow_add, mul_comm]
    exact lowEq_high_power hk2 _
  have hcalc : (U*Q).derivative+(D+E)*(U*Q)=
      U*(Q.derivative+D*Q)+(U.derivative+E*U)*Q := by
    rw [derivative_mul]
    ring
  have hCandidateU : LowEq n ((U*Q).derivative+(D+E)*(U*Q)) 0 := by
    rw [hcalc]
    have hA := (LowEq.refl n U).mul hDbase
    have hB := hUEzero.mul (LowEq.refl n Q)
    simpa only [mul_zero,zero_mul,zero_add] using hA.add hB
  have hComp := hPlow.derivative.add ((LowEq.refl n (D+E)).mul
    (hPlow.mono (Nat.le_succ n)))
  have hCandidate : LowEq n (P.derivative+(D+E)*P) 0 := hComp.trans hCandidateU
  have hActual : LowEq n (P.derivative+sumDerivative z*P) 0 := by
    intro j hj
    rw [coeff_zero]
    exact newton_remainder_low z j hj
  have hBoth := hActual.trans hCandidate.symm
  have hProd : LowEq n (sumDerivative z*P) ((D+E)*P) := by
    intro j hj
    have he := hBoth j hj
    simp only [coeff_add] at he
    exact add_left_cancel he
  have hDE := lowEq_cancel_right (recipPolynomial_coeff_zero z) hProd
  intro j hj
  have he := hDE j hj
  have hd : D.coeff j=(n:ℂ)*(q:ℂ)^(j+1) := by
    unfold D
    rw [sumDerivative_coeff_lt v hj]
    simp [powerSum,v,nsmul_eq_mul]
  have hE : E.coeff j=if j+1=k then (k:ℂ)*c else 0 := by
    unfold E
    rw [coeff_C_mul_X_pow]
    have hh : (j=k-1) ↔ j+1=k := by omega
    simp only [hh]
  rw [sumDerivative_coeff_lt z hj,coeff_add,hd,hE] at he
  exact he

/-- Consequently the sum of moduli of the constructed tuple is known
exactly, since all of its first-n power sums are nonnegative reals. -/
theorem corrected_powerTotal {n m : ℕ} {q : ℝ} (hmn : 2*m<n) (hq0 : 0≤q)
    (hc : 0<ratioAtOne n m q) (z : Fin n→ℂ)
    (hz : recipPolynomial z=correctedPoly n m q) :
    powerTotal z=(n:ℝ)*(∑ j∈range n,q^(j+1))+(n-m:ℕ)*(ratioAtOne n m q)⁻¹ := by
  let k := n-m
  let c := (ratioAtOne n m q)⁻¹
  have hk : 0<k := by dsimp [k]; omega
  have hkn : k-1<n := by dsimp [k]; omega
  have hc0 : 0≤c := inv_nonneg.mpr hc.le
  have hterm (j : ℕ) (hj:j<n) :
      ‖powerSum z (j+1)‖=(n:ℝ)*q^(j+1)+(if j=k-1 then (k:ℝ)*c else 0) := by
    rw [corrected_powerSums hmn z hz j hj]
    change ‖(n:ℂ)*(q:ℂ)^(j+1)+(if j+1=k then (k:ℂ)*(c:ℂ) else 0)‖=_
    have hh : (j+1=k) ↔ j=k-1 := by omega
    simp only [hh]
    by_cases he:j=k-1
    · simp only [he,if_true]
      rw [←Complex.ofReal_natCast,←Complex.ofReal_pow,←Complex.ofReal_mul,
        ←Complex.ofReal_natCast,←Complex.ofReal_mul,←Complex.ofReal_add]
      exact Complex.norm_of_nonneg (by positivity)
    · simp only [he,if_false,add_zero]
      rw [←Complex.ofReal_natCast,←Complex.ofReal_pow,←Complex.ofReal_mul]
      exact Complex.norm_of_nonneg (by positivity)
  unfold powerTotal
  rw [Finset.sum_congr rfl (fun j hj=>hterm j (mem_range.mp hj)),Finset.sum_add_distrib,
    ←Finset.mul_sum]
  have hsum : (∑ j∈range n,if j=k-1 then (k:ℝ)*c else 0)=(k:ℝ)*c := by
    rw [Finset.sum_eq_single (k-1)]
    · simp
    · intro j _ hj
      simp [hj]
    · simp [Finset.mem_range.mpr hkn]
  rw [hsum]

#print axioms corrected_powerSums
#print axioms corrected_powerTotal

end Erdos1983PowerSum
