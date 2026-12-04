module
public import F19Proof.FiniteSeparation
@[expose] public section
namespace F19
noncomputable section
open MeasureTheory Complex
open scoped BigOperators ComplexConjugate
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 600000

theorem normSqWave_nonneg {m:ℕ}(f:Wave m):0≤normSqWave f:=
    integral_nonneg fun _=>sq_nonneg _

theorem normSqWave_pos_of_wigner {m:ℕ}(f:Wave m)(hf:SquareWave f)(hW:0<wignerNorm f):
    0<normSqWave f:=by
  by_contra! h
  have hz: normSqWave f=0:=le_antisymm h (normSqWave_nonneg f)
  have hs:= (integral_eq_zero_iff_of_nonneg (fun y:Pos m=>sq_nonneg ‖f y‖) hf.2).mp hz
  have hzero : f=ᵐ[volume] (0:Wave m):=by
    filter_upwards [hs] with y hy
    change ‖f y‖^2=0 at hy
    change f y=0
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (f y)])
  have hcross (r:Phase m):crossWigner f f r=0:=by
    have ht := (measurePreserving_add_left (volume:Measure (Pos m)) (position r)).quasiMeasurePreserving.ae_eq_comp hzero
    unfold crossWigner
    have hi : (fun y:Pos m=>Complex.exp (2*Complex.I*(realDot (momentum r) y:ℂ))*
        star (f (position r+y))*f (position r-y))=ᵐ[volume] (fun _=>0) :=by
      filter_upwards [ht] with y hy
      change f (position r+y)=0 at hy
      simp [hy]
    rw [integral_congr_ae hi,integral_zero,mul_zero]
  unfold wignerNorm at hW
  simp_rw [hcross,norm_zero,integral_zero] at hW
  exact lt_irrefl _ hW

def normalizer {m:ℕ}(f:Wave m):ℂ:=(Real.sqrt (normSqWave f):ℂ)⁻¹
def normalizeWave {m:ℕ}(f:Wave m):Wave m:=fun y=>normalizer f*f y

theorem normalizer_ne {m:ℕ}(f:Wave m)(hf:0<normSqWave f):normalizer f≠0:=by
  unfold normalizer
  apply inv_ne_zero
  exact_mod_cast Real.sqrt_ne_zero'.mpr hf

theorem normalizer_factor {m:ℕ}(f:Wave m)(hf:0<normSqWave f):
    ‖normalizer f‖^2*normSqWave f=1:=by
  unfold normalizer
  rw [norm_inv,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    inv_pow,Real.sq_sqrt hf.le,inv_mul_cancel₀ hf.ne']

theorem normSqWave_scale {m:ℕ}(f:Wave m)(a:ℂ):
    normSqWave (fun y=>a*f y)=‖a‖^2*normSqWave f:=by
  unfold normSqWave
  simp_rw [norm_mul,mul_pow,integral_const_mul]

theorem normalize_physical {m:ℕ}(f:Wave m)(hf:SquareWave f)(hn:0<normSqWave f):
    PhysicalWave (normalizeWave f):=by
  refine ⟨(continuous_const.mul hf.1).measurable,?_,?_⟩
  · unfold normalizeWave
    simp_rw [norm_mul,mul_pow]
    exact hf.2.const_mul _
  · unfold normalizeWave
    rw [normSqWave_scale,normalizer_factor f hn]

theorem finite_observation_scale {m:ℕ}(f:Wave m)(hf:FiniteObservation f)(a:ℂ):
    FiniteObservation (fun y=>a*f y):=by
  constructor
  · simp_rw [coherentAmp_scale,norm_mul]
    exact hf.1.const_mul _
  · simp_rw [crossWigner_scale,norm_mul]
    exact hf.2.const_mul _

theorem normalized_violation {m:ℕ}(f:Wave m)(hf:SquareWave f)(hfin:FiniteObservation f)
    (h:((4:ℝ)^m)⁻¹*coherentNorm f^2<wignerNorm f):
    PhysicalWave (normalizeWave f) ∧ FiniteObservation (normalizeWave f) ∧
      ((8*Real.pi)^m)⁻¹*husimiMass (normalizeWave f)^2 < wignerNorm (normalizeWave f):=by
  have hW:0<wignerNorm f:=lt_of_le_of_lt (by positivity) h
  have hn:=normSqWave_pos_of_wigner f hf hW
  refine ⟨normalize_physical f hf hn,finite_observation_scale f hfin _,?_⟩
  rw [physical_ratio_identity]
  unfold normalizeWave
  rw [coherentNorm_scale,wignerNorm_scale,mul_pow]
  have ha:0<‖normalizer f‖^2:=pow_pos (norm_pos_iff.mpr (normalizer_ne f hn)) _
  have hh:=mul_lt_mul_of_pos_left h ha
  convert hh using 1 <;> ring

/-- The strict finite physical counterexample exists in every number of
modes from three upward. This is the multimode sharp-extension question,
not the still-open original single-mode conjecture. -/
theorem sharp_multimode_counterexample (m:ℕ)(hm:3≤m):ExplicitCounterexample m:=by
  have he:∃n:ℕ,m=n+3:=⟨m-3,by omega⟩
  obtain ⟨n,rfl⟩:=he
  obtain ⟨R,hR,hvio⟩:=physical_finite_violation n
  exact ⟨normalizeWave (sumPacket n R),
    normalized_violation _ (sum_sq n R) (sum_finite n R) hvio⟩

theorem sharp_multimode_false (m:ℕ)(hm:3≤m):¬SharpMultimode m:=
  counterexample_false m (sharp_multimode_counterexample m hm)

#print axioms sharp_multimode_counterexample
#print axioms sharp_multimode_false
end
end F19
