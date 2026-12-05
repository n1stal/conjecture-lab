module
public import PowerSumInteriorPolyRatio

@[expose] public section
namespace Erdos1983PowerSum
open Polynomial Finset
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 500000

/-- The derivative numerator of truncation divided by its binomial base. -/
def truncGate (n m:ℕ)(q:ℝ):ℂ :=
  (1-(q:ℂ))*(binomTrunc n m q).derivative.eval 1+
    (n:ℂ)*(q:ℂ)*(binomTrunc n m q).eval 1

lemma binomBase_gate_zero (n:ℕ)(q:ℝ):
    (1-(q:ℂ))*(binomBase n q).derivative.eval 1+
      (n:ℂ)*(q:ℂ)*(binomBase n q).eval 1=0:=by
  cases n with
  | zero => simp [binomBase]
  | succ k =>
    unfold binomBase
    rw [Polynomial.derivative_pow_succ]
    simp only [derivative_sub,derivative_one,derivative_C_mul_X,zero_sub,
      eval_mul,eval_sub,eval_neg,eval_one,eval_C,eval_X,eval_pow,mul_one,Nat.cast_succ]
    rw [pow_succ]
    ring

lemma truncGate_step {n m:ℕ}(hm:Even m)(q:ℝ):
    truncGate (n+1) m q=(1-(q:ℂ))*truncGate n m q+
      (n.choose m:ℂ)*(q:ℂ)^(m+1)*
        (((m+1:ℕ):ℂ)*(1-(q:ℂ))+((n+1:ℕ):ℂ)*(q:ℂ)):=by
  unfold truncGate
  rw [binomTrunc_step_even _ _ _ hm]
  simp only [derivative_add,derivative_mul,derivative_sub,
    derivative_one,derivative_C,derivative_X,derivative_pow_succ,zero_sub,zero_mul,zero_add,
    eval_mul,eval_add,eval_sub,eval_neg,eval_one,eval_C,eval_X,eval_pow,mul_one,
    Nat.cast_add,Nat.cast_one]
  simp only [pow_succ]
  ring

lemma truncGate_nonneg {n m:ℕ}{q:ℝ}(hm:Even m)(hmn:m≤n)(hq0:0<q)(hq1:q<1):
    ∃g:ℝ,0≤g ∧ truncGate n m q=(g:ℂ):=by
  obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le hmn
  induction d with
  | zero =>
    refine ⟨0,le_rfl,?_⟩
    simpa only [Nat.add_zero,truncGate,binomTrunc_full,Complex.ofReal_zero]
      using binomBase_gate_zero m q
  | succ d ih =>
    obtain ⟨g,hg,hg'⟩:=ih (by omega)
    refine ⟨(1-q)*g+((m+d).choose m:ℝ)*q^(m+1)*
      (((m+1:ℕ):ℝ)*(1-q)+((m+d+1:ℕ):ℝ)*q),by positivity,?_⟩
    rw [Nat.add_succ,truncGate_step hm,hg']
    push_cast
    ring

lemma binomTrunc_eval_one_positive {n m:ℕ}{q:ℝ}(_hm:Even m)(_hmn:m≤n)
    (_hq0:0<q)(hq1:q<1):
    (binomTrunc n m q).eval 1=
      (ratioAtOne n m q*(1-q)^n:ℝ):=by
  have hD:1-(q:ℂ)≠0:=by
    exact_mod_cast (sub_pos.mpr hq1).ne'
  have hr:=ratioAtOne_cast n m q
  have he:=((eq_div_iff (pow_ne_zero _ hD)).mp hr).symm
  push_cast
  exact he

/-- The distinguished boundary root is simple. This is algebraic, using
finite Pascal differentiation rather than a limiting power series. -/
lemma correctedPoly_derivative_one_ne_zero {n m:ℕ}{q:ℝ}(hm:Even m)(hmn:m<n)
    (hq0:0<q)(hq1:q<1):(correctedPoly n m q).derivative.eval 1≠0:=by
  have hR:0<ratioAtOne n m q:=ratioAtOne_pos hm hmn.le hq0 hq1
  have hbase:=binomBase_gate_zero n q
  obtain ⟨g,hg,hg'⟩:=truncGate_nonneg hm hmn.le hq0 hq1
  have hT:=binomTrunc_eval_one_positive hm hmn.le hq0 hq1
  have hEq:(binomBase n q).eval 1=
    ((ratioAtOne n m q)⁻¹:ℂ)*(binomTrunc n m q).eval 1:=by
    have he:=correctedPoly_eval_one hm hmn hq0 hq1
    simp only [correctedPoly,eval_sub,eval_mul,eval_C,eval_pow,eval_X,one_pow,mul_one] at he
    exact sub_eq_zero.mp he
  have hD:(1-(q:ℂ))*(correctedPoly n m q).derivative.eval 1=
      -((ratioAtOne n m q)⁻¹:ℂ)*
        ((1-(q:ℂ))*((n-m:ℕ):ℂ)*(binomTrunc n m q).eval 1+truncGate n m q):=by
    calc
      _=((1-(q:ℂ))*(binomBase n q).derivative.eval 1+
          (n:ℂ)*(q:ℂ)*(binomBase n q).eval 1)-
        ((ratioAtOne n m q)⁻¹:ℂ)*
          ((1-(q:ℂ))*((n-m:ℕ):ℂ)*(binomTrunc n m q).eval 1+truncGate n m q)-
        (n:ℂ)*(q:ℂ)*((binomBase n q).eval 1-
          ((ratioAtOne n m q)⁻¹:ℂ)*(binomTrunc n m q).eval 1):=by
          simp only [correctedPoly,truncGate,derivative_sub,derivative_mul,derivative_C,
            derivative_X_pow,zero_mul,zero_add,eval_mul,eval_add,eval_sub,eval_C,
            eval_pow,eval_X,one_pow,mul_one]
          ring
      _=_:=by rw [hbase,hEq]; ring
  rw [hg',hT] at hD
  have hk:0<((n-m:ℕ):ℝ):=by exact_mod_cast Nat.sub_pos_of_lt hmn
  have hDpos:0<1-q:=sub_pos.mpr hq1
  have hs:0<(ratioAtOne n m q)⁻¹*
      ((1-q)*((n-m:ℕ):ℝ)*(ratioAtOne n m q*(1-q)^n)+g):=by positivity
  intro hz
  rw [hz,mul_zero] at hD
  have hc:(0:ℂ)=(-(ratioAtOne n m q)⁻¹*
      ((1-q)*((n-m:ℕ):ℝ)*(ratioAtOne n m q*(1-q)^n)+g):ℝ):=by
    push_cast
    push_cast at hD
    exact hD
  have hr:(0:ℝ)=-(ratioAtOne n m q)⁻¹*
      ((1-q)*((n-m:ℕ):ℝ)*(ratioAtOne n m q*(1-q)^n)+g):=by
    exact_mod_cast hc
  linarith

#print axioms correctedPoly_derivative_one_ne_zero
end
end Erdos1983PowerSum
