import RecoveredCellData
import RecoveredRankFlow
open Real Set MeasureTheory
open scoped BigOperators Interval
noncomputable section
namespace FranklRecovery.Features
open Rank
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 2300000

/-- The exact signed cell prices are a divergence of nonnegative face prices.
Summation by parts works for any real test vector, not just our profile bank. -/
theorem flow_telescope (i:Fin 14)(v:Fin 12→ℝ):
    (∑k:Fin 12,(cells k).flow i*v k)=
      ∑j:Fin 11,(flowPrices j i:ℝ)*(v j.castSucc-v j.succ):=by
  let A(k:Fin 12):ℝ:=(price k.val i:ℚ)
  let B(k:Fin 12):ℝ:=((if k.val=0 then 0 else price (k.val-1) i :ℚ):ℝ)
  have F(k:Fin 12):(cells k).flow i=A k-B k:=by
    change (((rCells k).flow i:ℚ):ℝ)=_
    rw [flow_eq_check];push_cast;rfl
  have AL:A (Fin.last 11)=0:=by simp [A,price]
  have B0:B 0=0:=by simp [B]
  have Ac(j:Fin 11):A j.castSucc=(flowPrices j i:ℝ):=by simp [A,price,j.isLt]
  have Bs(j:Fin 11):B j.succ=(flowPrices j i:ℝ):=by simp [B,price,j.isLt]
  calc
    _=(∑k:Fin 12,A k*v k)-(∑k:Fin 12,B k*v k):=by simp_rw [F,sub_mul,Finset.sum_sub_distrib]
    _= (∑j:Fin 11,(flowPrices j i:ℝ)*v j.castSucc)-
      ∑j:Fin 11,(flowPrices j i:ℝ)*v j.succ:=by
        rw [Fin.sum_univ_castSucc (fun k:Fin 12=>A k*v k),Fin.sum_univ_succ (fun k:Fin 12=>B k*v k)]
        simp only [AL,B0,Ac,Bs,zero_mul,add_zero,zero_add]
    _=_:=by simp_rw [mul_sub,Finset.sum_sub_distrib]

/-- A nondecreasing function's integral on simultaneous consecutive
12ths is ordered, with the explicitly verified nonnegative prices. -/
theorem flow_scalar_nonpos (i:Fin 14)(f:ℝ→ℝ)(hc:Continuous f)(hm:MonotoneOn f (Icc 0 1)):
    (∑k:Fin 12,(cells k).flow i*(∫t in (cells k).a..(cells k).b,f t))≤0:=by
  rw [flow_telescope i (fun k:Fin 12=>∫t in (cells k).a..(cells k).b,f t)]
  apply Finset.sum_nonpos
  intro j _
  obtain ⟨_,_,_,haL,hbL,_⟩:=cells_basic j.castSucc
  obtain ⟨_,_,_,haR,hbR,_⟩:=cells_basic j.succ
  simp only [Fin.val_castSucc,Fin.val_succ,Nat.cast_succ] at haL hbL haR hbR
  rw [haL,hbL,haR,hbR]
  apply adjacent_flow_nonpos f hc hm
  · positivity
  · linarith
  · linarith
  · have h: (j.val:ℝ)≤10:=by exact_mod_cast (show j.val≤10 by omega)
    linarith
  · ring
  · exact_mod_cast price_nonneg_raw j i

/-- Complete exact integral consumption by all fourteen flow probes. No
discretized replacement of the Bernstein rank density is used. -/
theorem integrated_flow_nonpos (f:Fin 14→ℝ→ℝ)(C:∀i,Continuous (f i))
    (M:∀i,MonotoneOn (f i) (Icc 0 1)):
    (∑k:Fin 12, ∫t in (cells k).a..(cells k).b, ∑i:Fin 14,(cells k).flow i*f i t)≤0:=by
  have E(k:Fin 12):(∫t in (cells k).a..(cells k).b,∑i:Fin 14,(cells k).flow i*f i t)=
    ∑i:Fin 14,(cells k).flow i*(∫t in (cells k).a..(cells k).b,f i t):=by
    rw [intervalIntegral.integral_finsetSum]
    · simp_rw [intervalIntegral.integral_const_mul]
    · intro i _
      exact (continuous_const.mul (C i)).intervalIntegrable _ _
  simp_rw [E]
  rw [Finset.sum_comm]
  exact Finset.sum_nonpos (fun i _=>flow_scalar_nonpos i (f i) (C i) (M i))

#print axioms integrated_flow_nonpos
end FranklRecovery.Features

