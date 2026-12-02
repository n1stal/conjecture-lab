module
public import MomentAsymptotic

@[expose] public section
open Polynomial Finset Real
namespace WangMomentSharp

theorem T_coeff_parity (n j:ℕ)(hne:n%2≠j%2) :
    (Chebyshev.T ℝ (n:ℤ)).coeff j=0 := by
  induction n using Nat.twoStepInduction generalizing j with
  | zero =>
    have hj:j≠0:=by intro h;subst j;exact hne rfl
    simp [Chebyshev.T_zero,coeff_one,hj]
  | one =>
    have hj:j≠1:=by intro h;subst j;exact hne rfl
    simp [Chebyshev.T_one,coeff_X,Ne.symm hj]
  | more n ih1 ih2 =>
    have hh:(Chebyshev.T ℝ ((n+2:ℕ):ℤ))=
        C 2*X*Chebyshev.T ℝ ((n+1:ℕ):ℤ)-Chebyshev.T ℝ n:=by
      push_cast
      exact Chebyshev.T_add_two ℝ _
    rw [hh,coeff_sub,mul_assoc,coeff_C_mul,ih1 j (by omega)]
    cases j with
    | zero => simp
    | succ j =>
      rw [coeff_X_mul,ih2 j (by omega)]
      simp

theorem moment_cheb_zero {I:Type*}[Fintype I] (v:I→ℝ)(k:ℕ)(hk:1≤k)
    (hm:∀ j,1≤j→j≤k→∑ i,(v i)^(2*j+1)=0):
    ∑ i, (v i)^2*(Chebyshev.T ℝ ((2*k-1:ℕ):ℤ)).eval (v i)=0 := by
  let p:=Chebyshev.T ℝ ((2*k-1:ℕ):ℤ)
  have hd:p.natDegree<2*k:=by dsimp[p];rw [Chebyshev.natDegree_T,Int.natAbs_natCast];omega
  have he(i:I):(v i)^2*p.eval (v i)=∑ j∈range (2*k),p.coeff j*(v i)^(j+2):=by
    rw [eval_eq_sum_range' hd,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [pow_add];ring
  change ∑ i,(v i)^2*p.eval (v i)=0
  simp_rw [he]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j hj
  rw [←Finset.mul_sum]
  by_cases h:j%2=0
  · have hz:p.coeff j=0:=T_coeff_parity _ _ (by omega)
    rw [hz,zero_mul]
  · have hh:j=2*(j/2)+1:=by omega
    have hu:j+2=2*(j/2+1)+1:=by omega
    rw [hu,hm (j/2+1) (by omega) (by have hlt:=mem_range.mp hj;omega),mul_zero]

theorem cheb_abs_on_unit (n:ℕ)(x:ℝ)(hx:|x|≤1) :
    |(Chebyshev.T ℝ (n:ℤ)).eval x|≤1:=by
  have h:=abs_le.mp hx
  rw [←Real.cos_arccos h.1 h.2,Chebyshev.T_real_cos]
  exact abs_cos_le_one _

/-- Source equation (3.41), on the actual finite list with a unique top
entry and every other entry in [-1,1]. -/
theorem source_cheb_top {I:Type*}[Fintype I][DecidableEq I]
    (v:I→ℝ)(i0:I)(k:ℕ)(hk:1≤k)(hrest:∀i≠i0,|v i|≤1)
    (hm:∀ j,1≤j→j≤k→∑ i,(v i)^(2*j+1)=0):
    (v i0)^2*(Chebyshev.T ℝ ((2*k-1:ℕ):ℤ)).eval (v i0) ≤ ∑ i,(v i)^2 := by
  have hzero:=moment_cheb_zero v k hk hm
  let T:=Chebyshev.T ℝ ((2*k-1:ℕ):ℤ)
  change ∑ i,(v i)^2*T.eval (v i)=0 at hzero
  rw [←Finset.sum_erase_add _ _ (mem_univ i0)] at hzero
  have hsum : -(∑ i ∈ univ.erase i0,(v i)^2*T.eval (v i))≤∑ i∈univ.erase i0,(v i)^2:=by
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro i hi
    have h:=abs_le.mp (cheb_abs_on_unit (2*k-1) (v i) (hrest i (mem_erase.mp hi).1))
    have h' := mul_le_mul_of_nonneg_left (show -T.eval (v i)≤1 by linarith) (sq_nonneg (v i))
    linarith
  rw [←Finset.sum_erase_add _ _ (mem_univ i0)]
  change (v i0)^2*T.eval (v i0)≤_
  linarith [sq_nonneg (v i0)]

#print axioms source_cheb_top
end WangMomentSharp
