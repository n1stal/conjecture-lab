module
public import F16Proof.RenyiHighEndgame
@[expose] public section
/-! Literal Rényi moments below exponent one, including infinite
moments, from the elementary exponential tangent and stronger Shannon gap. -/
namespace F16
noncomputable section
open MeasureTheory Filter Set Complex
open scoped ENNReal BigOperators RealInnerProductSpace
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

variable {m:ℕ}
local notation "ν" => (volume : Measure (Phase m))

theorem B_power_integrable_of_renyi_finite (ρ:DensitySpectrum m)(hρ:WignerPositive ρ)
    (α:ℝ)(hα:0<α)(hfin:renyiIntegral ρ α≠⊤):
    Integrable (fun z=>(B ρ z)^α) ν:=by
  rw [renyi_rescaled ρ hρ α] at hfin
  let P:ℝ:=Real.pi^m
  have hp:0<P:=by unfold P;positivity
  have hc:0<(P⁻¹)^α*(P/M m):=mul_pos (Real.rpow_pos_of_pos (inv_pos.mpr hp) _) (div_pos hp (M_pos m))
  have hI:(∫⁻ z,ENNReal.ofReal ((B ρ z)^α))≠⊤:=by
    intro h
    rw [h,ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne'] at hfin
    exact hfin rfl
  have hm:Measurable (fun z=>(B ρ z)^α):=
    (Real.continuous_rpow_const hα.le).measurable.comp (B_measurable ρ)
  exact (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable
    (Eventually.of_forall fun z=>Real.rpow_nonneg (B_nonneg ρ hρ z) _)).mp hI

theorem rpow_exp_fact {x α:ℝ}(hx:0<x):
    x^α=x*Real.exp (-(1-α)*Real.log x):=by
  calc
    _ = Real.exp (Real.log x*α) :=Real.rpow_def_of_pos hx α
    _ = Real.exp (Real.log x+ (-(1-α)*Real.log x)) :=by congr 1;ring
    _ = _ :=by rw [Real.exp_add,Real.exp_log hx]

theorem logterm_le_power {x α:ℝ}(hx:0≤x)(hα:0<α)(hα1:α<1):
    -x*Real.log x≤x^α/(1-α):=by
  rcases eq_or_lt_of_le hx with h|h
  · rw [←h,Real.zero_rpow hα.ne'];simp
  apply (le_div_iff₀ (sub_pos.mpr hα1)).mpr
  rw [rpow_exp_fact h]
  have he:=Real.add_one_le_exp (-(1-α)*Real.log x)
  have hm:=mul_le_mul_of_nonneg_left he hx
  linarith

theorem logDensity_integrable_of_power (ρ:DensitySpectrum m)(hρ:WignerPositive ρ)
    (α:ℝ)(hα:0<α)(hα1:α<1)(hI:Integrable (fun z=>(B ρ z)^α) ν):
    Integrable (logDensityTerm ρ) ν:=by
  apply (hI.div_const (1-α)).mono' (logDensity_measurable ρ).aestronglyMeasurable
  exact Eventually.of_forall fun z=>by
    rw [Real.norm_of_nonneg (logDensity_nonneg ρ hρ z)]
    exact logterm_le_power (B_nonneg ρ hρ z) hα hα1

theorem exp_tangent_power {x α L:ℝ}(hx:0≤x)(hα:0<α):
    Real.exp ((1-α)*L)*(x+(1-α)*(-x*Real.log x-L*x))≤x^α:=by
  rcases eq_or_lt_of_le hx with h|hp
  · rw [←h,Real.zero_rpow hα.ne'];simp
  have hE:=Real.add_one_le_exp ((1-α)*(-Real.log x-L))
  have hmul:=mul_le_mul_of_nonneg_left hE (show 0≤x*Real.exp ((1-α)*L) by positivity)
  have hEq1:x*Real.exp ((1-α)*L)*((1-α)*(-Real.log x-L)+1)=
      Real.exp ((1-α)*L)*(x+(1-α)*(-x*Real.log x-L*x)):=by ring
  have hEq2:x*Real.exp ((1-α)*L)*Real.exp ((1-α)*(-Real.log x-L))=x^α:=by
    rw [mul_assoc,←Real.exp_add,rpow_exp_fact hp]
    congr 2
    ring
  rw [hEq1,hEq2] at hmul
  exact hmul

theorem power_log_tangent_integral (ρ:DensitySpectrum m)(hρ:WignerPositive ρ)(α:ℝ)
    (hα:0<α)(hα1:α<1)(hI:Integrable (fun z=>(B ρ z)^α) ν)
    (hl:Integrable (logDensityTerm ρ) ν):
    Real.exp ((1-α)*((M m)⁻¹*(∫ z,logDensityTerm ρ z)))≤
      (M m)⁻¹*(∫ z,(B ρ z)^α):=by
  let L:ℝ:=(M m)⁻¹*(∫ z,logDensityTerm ρ z)
  let B0:=B ρ
  have hB:Integrable B0 ν:=B_integrable ρ hρ
  have hL:Integrable (fun z=>L*B0 z) ν:=hB.const_mul _
  have hD:Integrable (fun z=>logDensityTerm ρ z-L*B0 z) ν:=hl.sub hL
  have hD':Integrable (fun z=>(1-α)*(logDensityTerm ρ z-L*B0 z)) ν:=hD.const_mul _
  have hS:Integrable (fun z=>B0 z+(1-α)*(logDensityTerm ρ z-L*B0 z)) ν:=hB.add hD'
  have hT:Integrable (fun z=>Real.exp ((1-α)*L)*(B0 z+(1-α)*(logDensityTerm ρ z-L*B0 z))) ν:=
    hS.const_mul _
  have hpt(z:Phase m):Real.exp ((1-α)*L)*(B0 z+(1-α)*(logDensityTerm ρ z-L*B0 z))≤
      (B ρ z)^α:=exp_tangent_power (B_nonneg ρ hρ z) hα
  have h:=integral_mono hT hI hpt
  rw [integral_const_mul,integral_add hB hD',integral_const_mul,integral_sub hl hL,
    integral_const_mul,show (∫ z,B0 z)=M m from B_mass ρ hρ] at h
  have hEq:L*M m=∫ z,logDensityTerm ρ z:=by unfold L;field_simp [M_ne_zero m]
  rw [hEq,sub_self,mul_zero,add_zero] at h
  have hM:=M_pos m
  change Real.exp ((1-α)*L)≤_
  have h':(M m)⁻¹*(Real.exp ((1-α)*L)*M m)≤(M m)⁻¹*(∫ z,(B ρ z)^α):=
    mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hM.le)
  have hh:(M m)⁻¹*(Real.exp ((1-α)*L)*M m)=Real.exp ((1-α)*L):=by field_simp [M_ne_zero m]
  rwa [hh] at h'

theorem physical_moment_power_lower (ρ:DensitySpectrum m)(hρ:WignerPositive ρ)(α:ℝ)
    (hα:0<α)(hα1:α<1)(hI:Integrable (fun z=>(B ρ z)^α) ν)
    (hl:Integrable (logDensityTerm ρ) ν):
    ENNReal.ofReal (Real.exp ((1-α)*((M m)⁻¹*(∫ z,logDensityTerm ρ z)+(m:ℝ)*Real.log Real.pi)))≤
      renyiIntegral ρ α:=by
  let P:ℝ:=Real.pi^m
  let L:ℝ:=(M m)⁻¹*(∫ z,logDensityTerm ρ z)
  have hp:0<P:=by unfold P;positivity
  have hC:0<(P⁻¹)^α*(P/M m):=mul_pos (Real.rpow_pos_of_pos (inv_pos.mpr hp) _) (div_pos hp (M_pos m))
  rw [renyi_rescaled ρ hρ α,←ofReal_integral_eq_lintegral_ofReal hI
    (Eventually.of_forall fun z=>Real.rpow_nonneg (B_nonneg ρ hρ z) _),
    ←ENNReal.ofReal_mul hC.le]
  have h1:=power_log_tangent_integral ρ hρ α hα hα1 hI hl
  have hPlog:Real.log P=(m:ℝ)*Real.log Real.pi:=by unfold P;rw [Real.log_pow]
  have hPfactor:(P⁻¹)^α*P=Real.exp ((1-α)*Real.log P):=by
    calc
      _ = Real.exp (-Real.log P*α)*Real.exp (Real.log P) :=by
        rw [Real.rpow_def_of_pos (inv_pos.mpr hp),Real.log_inv,Real.exp_log hp]
      _ = _ :=by rw [←Real.exp_add];congr 1;ring
  have heq:((P⁻¹)^α*(P/M m))*(∫ z,(B ρ z)^α)=
      Real.exp ((1-α)*Real.log P)*((M m)⁻¹*(∫ z,(B ρ z)^α)):=by
    rw [←hPfactor];ring
  apply ENNReal.ofReal_le_ofReal
  change Real.exp ((1-α)*(L+(m:ℝ)*Real.log Real.pi))≤
    ((P⁻¹)^α*(P/M m))*(∫ z,(B ρ z)^α)
  rw [heq,←hPlog, mul_add,Real.exp_add]
  rw [mul_comm (Real.exp ((1-α)*L))]
  exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le

theorem renyi_gap_low (ρ:DensitySpectrum m)(hρ:WignerPositive ρ)(hm:0<m)
    (α:ℝ)(hα:0<α)(hα1:α<1):
    ENNReal.ofReal (Real.exp ((1-α)*((m:ℝ)*Real.log (2*Real.pi)+(2-α)/4000)))<
      renyiIntegral ρ α:=by
  by_cases htop:renyiIntegral ρ α=⊤
  · rw [htop];exact ENNReal.ofReal_lt_top
  have hI:=B_power_integrable_of_renyi_finite ρ hρ α hα htop
  have hl:=logDensity_integrable_of_power ρ hρ α hα hα1 hI
  have h:=uniform_shannon_gap_960 m hm ρ hρ
  rw [shannon_rescaled ρ hρ,logDensityIntegral,
    ←ofReal_integral_eq_lintegral_ofReal hl (Eventually.of_forall (logDensity_nonneg ρ hρ)),
    ←ENNReal.ofReal_mul (inv_nonneg.mpr (M_pos m).le)] at h
  let L:ℝ:=(M m)⁻¹*(∫ z,logDensityTerm ρ z)
  have hL:0≤L:=mul_nonneg (inv_nonneg.mpr (M_pos m).le)
    (integral_nonneg (logDensity_nonneg ρ hρ))
  have hP:0≤(m:ℝ)*Real.log Real.pi:=
    mul_nonneg (by positivity) (Real.log_nonneg (by linarith [Real.pi_gt_three]))
  change ENNReal.ofReal ((m:ℝ)*Real.log (2*Real.pi)+1/960)<
    ENNReal.ofReal L+ENNReal.ofReal ((m:ℝ)*Real.log Real.pi) at h
  rw [←ENNReal.ofReal_add hL hP] at h
  have hstrict:= (ENNReal.ofReal_lt_ofReal_iff' |>.mp h).1
  have htarget:(m:ℝ)*Real.log (2*Real.pi)+(2-α)/4000<L+(m:ℝ)*Real.log Real.pi:=by linarith
  have hlt:=Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left htarget (sub_pos.mpr hα1))
  exact ((ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mpr hlt).trans_le
    (physical_moment_power_lower ρ hρ α hα hα1 hI hl)

/-- Full literal all-physical-density two-sided exponentiated Rényi target.
In particular no infinite positive moment is interpreted as a zero log. -/
theorem uniform_renyi_gap : RenyiTarget:=by
  unfold RenyiTarget
  intro m hm ρ hρ α ha hb
  dsimp
  by_cases h1:α=1
  · subst α
    simpa [show (2:ℝ)-1=1 by norm_num] using uniform_shannon_gap m hm ρ hρ
  by_cases h2:α<1
  · simp only [h1,ite_false,h2,ite_true]
    exact renyi_gap_low ρ hρ hm α ha h2
  · simp only [h1,ite_false,h2]
    exact renyi_gap_high ρ hρ hm α (lt_of_le_of_ne (le_of_not_gt h2) (Ne.symm h1)) hb

#print axioms uniform_renyi_gap
end
end F16
