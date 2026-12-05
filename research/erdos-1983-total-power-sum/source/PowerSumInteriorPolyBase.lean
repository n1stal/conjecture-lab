module
public import PowerSumBase
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section
namespace Erdos1983PowerSum
open Polynomial Finset
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 500000

def binomBase (n:ℕ)(q:ℝ):Polynomial ℂ := (1-C (q:ℂ)*X)^n

def binomTrunc (n m:ℕ)(q:ℝ):Polynomial ℂ :=
  ∑j∈Finset.range (m+1),C (((-q)^j*(n.choose j:ℝ):ℝ):ℂ)*X^j

def ratioAtOne (n m:ℕ)(q:ℝ):ℝ :=
  (∑j∈Finset.range (m+1),(-q)^j*(n.choose j:ℝ))/(1-q)^n

def correctedPoly (n m:ℕ)(q:ℝ):Polynomial ℂ :=
  binomBase n q-C ((ratioAtOne n m q)⁻¹:ℂ)*X^(n-m)*binomTrunc n m q

/-- A finite partial binomial sum, over any commutative ring. -/
def partialPower {R:Type*}[CommRing R](n m:ℕ)(b:R):R :=
  ∑j∈Finset.range (m+1),(n.choose j:R)*b^j

lemma partialPower_succ {R:Type*}[CommRing R](n m:ℕ)(b:R):
    partialPower n (m+1) b=partialPower n m b+(n.choose (m+1):R)*b^(m+1):=by
  unfold partialPower
  rw [Finset.sum_range_succ]

lemma partialPower_zero {R:Type*}[CommRing R](n:ℕ)(b:R):
    partialPower n 0 b=1:=by simp [partialPower]

/-- Pascal identity for a truncated binomial: the single omitted last
term has exactly the sign that will give a finite positive ratio. -/
lemma partialPower_step {R:Type*}[CommRing R](n m:ℕ)(b:R):
    partialPower (n+1) m b=(1+b)*partialPower n m b-(n.choose m:R)*b^(m+1):=by
  induction m with
  | zero =>
    simp [partialPower_zero]
  | succ m ih =>
    rw [partialPower_succ,partialPower_succ,ih,Nat.choose_succ_succ']
    push_cast
    rw [pow_succ b (m+1)]
    ring

lemma partialPower_full {R:Type*}[CommRing R](n:ℕ)(b:R):
    partialPower n n b=(1+b)^n:=by
  rw [add_comm (1:R) b,add_pow]
  unfold partialPower
  apply Finset.sum_congr rfl
  intro j _
  simp [mul_comm]

lemma binomBase_eval (n:ℕ)(q:ℝ)(z:ℂ):
    (binomBase n q).eval z=(1-(q:ℂ)*z)^n:=by
  simp [binomBase]

lemma binomTrunc_eval (n m:ℕ)(q:ℝ)(z:ℂ):
    (binomTrunc n m q).eval z=partialPower n m (-(q:ℂ)*z):=by
  unfold binomTrunc partialPower
  rw [Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]
  push_cast
  rw [mul_pow]
  ring

lemma binomTrunc_full (n:ℕ)(q:ℝ):binomTrunc n n q=binomBase n q:=by
  apply Polynomial.funext
  intro z
  rw [binomTrunc_eval,binomBase_eval,partialPower_full]
  congr 1
  ring

lemma binomTrunc_step_even (n m:ℕ)(q:ℝ)(hm:Even m):
    binomTrunc (n+1) m q=(1-C (q:ℂ)*X)*binomTrunc n m q+
      C (n.choose m:ℂ)*(C (q:ℂ)*X)^(m+1):=by
  apply Polynomial.funext
  intro z
  simp only [Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_mul,
    Polynomial.eval_one,Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_pow]
  rw [binomTrunc_eval,binomTrunc_eval,partialPower_step]
  have he:(-(q:ℂ)*z)^(m+1)=-(((q:ℂ)*z)^(m+1)):=by
    rw [show -(q:ℂ)*z=-((q:ℂ)*z) by ring,pow_succ,hm.neg_pow,pow_succ]
    ring
  rw [he]
  ring

lemma binomTrunc_degree (n m:ℕ)(q:ℝ):(binomTrunc n m q).natDegree≤m:=by
  unfold binomTrunc
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j hj
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))

lemma binomBase_degree (n:ℕ)(q:ℝ):(binomBase n q).natDegree≤n:=by
  unfold binomBase
  have hd:(1-C (q:ℂ)*X :Polynomial ℂ).natDegree≤1:=by
    apply (natDegree_sub_le _ _).trans
    apply max_le (by simp)
    simpa using (Polynomial.natDegree_C_mul_X_pow_le (q:ℂ) 1)
  simpa using Polynomial.natDegree_pow_le_of_le n hd

lemma correctedPoly_degree {n m:ℕ}(hmn:m≤n)(q:ℝ):
    (correctedPoly n m q).natDegree≤n:=by
  unfold correctedPoly
  apply (natDegree_sub_le _ _).trans
  apply max_le (binomBase_degree _ _)
  calc
    _≤(C ((ratioAtOne n m q)⁻¹:ℂ)*X^(n-m)).natDegree+
          (binomTrunc n m q).natDegree:=natDegree_mul_le
    _≤(n-m)+m:=Nat.add_le_add (Polynomial.natDegree_C_mul_X_pow_le _ _) (binomTrunc_degree _ _ _)
    _=n:=by omega

lemma correctedPoly_coeff_zero {n m:ℕ}(hmn:m<n)(q:ℝ):
    (correctedPoly n m q).coeff 0=1:=by
  rw [coeff_zero_eq_eval_zero]
  have h:n-m≠0:=by omega
  simp [correctedPoly,binomBase_eval,h]

lemma binomTrunc_coeff_low {n m j:ℕ}{q:ℝ}(hj:j≤m):
    (binomTrunc n m q).coeff j=(((-q)^j*(n.choose j:ℝ):ℝ):ℂ):=by
  unfold binomTrunc
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    rw [ite_eq_right hk.symm]
  · intro hh
    exact False.elim (hh (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hj)))

lemma binomTrunc_coeff_eq_base {n m:ℕ}{q:ℝ}{j:ℕ}
    (hj:j≤m)(hm:m≤n):
    (binomTrunc n m q).coeff j=(binomBase n q).coeff j:=by
  rw [←binomTrunc_full]
  rw [binomTrunc_coeff_low hj,binomTrunc_coeff_low (hj.trans hm)]

lemma ratioAtOne_cast (n m:ℕ)(q:ℝ):
    (ratioAtOne n m q:ℂ)=(binomTrunc n m q).eval 1/(1-(q:ℂ))^n:=by
  unfold ratioAtOne binomTrunc
  rw [Polynomial.eval_finsetSum]
  push_cast
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp

#print axioms binomTrunc_step_even
end
end Erdos1983PowerSum
