module
public import FinalCore
@[expose] public section
namespace BinaryMW
open Finset Module Submodule Classical
noncomputable section
variable {n r:ℕ}

theorem liftAxis_mono (A:Columns n r){x y:ℝ}(hx:2≤x)(hxy:x≤y): liftAxis A x≤liftAxis A y := by
  unfold liftAxis
  exact Finset.sum_le_sum (fun S _=>pow_le_pow_left₀ (by linarith) (by linarith) _)

theorem rightAxis_positive_form (A:Columns n r){x:ℝ}(hx:2≤x) :
    rightAxis A x = ∑ S:Finset (Fin n),(x+1)^S.card*(x-1)^(S.card-rk A S):=by
  unfold rightAxis
  apply Finset.sum_congr rfl
  intro S _
  rw [show x*x-1=(x+1)*(x-1) by ring,mul_pow,mul_div_assoc,pow_sub₀ (x-1) (by linarith) (rk_le_card A S),div_eq_mul_inv]

theorem rightAxis_mono (A:Columns n r){x y:ℝ}(hx:2≤x)(hxy:x≤y): rightAxis A x≤rightAxis A y := by
  rw [rightAxis_positive_form A hx,rightAxis_positive_form A (hx.trans hxy)]
  apply Finset.sum_le_sum
  intro S _
  exact mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith) _) (pow_le_pow_left₀ (by linarith) (by linarith) _) (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)

theorem axis_product_bound_interval (A:Columns (3*m) (2*m)) (hV:span F (Set.range A)=⊤) {x y:ℝ}
    (hy:2≤y) (hx:0≤x) (hxy:x≤y)
    (hL:liftAxis A y≤64*(growth y)^m)(hR:rightAxis A y≤64*(growth y)^(2*m)) :
    tutte (doubled A) x 0*tutte (doubled A) 0 x≤4096*(growth y)^(3*m) := by
  have hg:0≤growth y:=le_trans (by norm_num) (growth_ge_eight hy)
  have hL':|tutte (doubled A) x 0|≤64*(growth y)^m:=by
    by_cases hx2:2≤x
    · exact (left_axis_bound A hV (by linarith)).trans ((liftAxis_mono A hx2 hxy).trans hL)
    · have h:=small_left A hV hx (by linarith)
      have hpow: (2:ℝ)^(3*m)≤(growth y)^m:=by
        rw [pow_mul]
        norm_num
        exact pow_le_pow_left₀ (by norm_num) (growth_ge_eight hy) m
      linarith [pow_nonneg hg m]
  have hR':|tutte (doubled A) 0 x|≤64*(growth y)^(2*m):=by
    by_cases hx2:2≤x
    · exact (right_axis_bound A hV (by linarith)).trans ((rightAxis_mono A hx2 hxy).trans hR)
    · have h:=small_right A hx (by linarith)
      have hpow:(2:ℝ)^(2*(3*m))≤(growth y)^(2*m):=by
        rw [show 2*(3*m)=3*(2*m) by omega,pow_mul]
        norm_num
        exact pow_le_pow_left₀ (by norm_num) (growth_ge_eight hy) (2*m)
      linarith [pow_nonneg hg (2*m)]
  calc
    _ ≤ |tutte (doubled A) x 0*tutte (doubled A) 0 x|:=le_abs_self _
    _ ≤ (64*(growth y)^m)*(64*(growth y)^(2*m)):=by
      rw [abs_mul]
      exact mul_le_mul hL' hR' (abs_nonneg _) (by positivity)
    _ = _ := by rw [mul_mul_mul_comm,←pow_add,show m+2*m=3*m by omega];norm_num
#print axioms axis_product_bound_interval
end
end BinaryMW
