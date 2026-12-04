module
public import F16Proof.RenyiScalar
@[expose] public section
/-! Literal extended physical power moments and their exact relation to
the nonnegative mixed-state Hellinger profile. -/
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

theorem renyi_rescaled (ρ:DensitySpectrum m)(hρ:WignerPositive ρ)(α:ℝ):
    renyiIntegral ρ α=
      ENNReal.ofReal (((Real.pi^m)⁻¹)^α*(Real.pi^m/M m))*
        (∫⁻ z,ENNReal.ofReal ((B ρ z)^α)):=by
  let P:ℝ:=Real.pi^m
  have hP:0<P:=by unfold P;positivity
  let K:ℝ:=(P⁻¹)^α
  have hK:0≤K:=Real.rpow_nonneg (inv_nonneg.mpr hP.le) _
  have he(r:Phase m):Real.rpow (physicalWigner ρ r) α=K*(B ρ (physicalRescale m r))^α:=by
    rw [Wigner_rescale,←physicalRescale_apply]
    exact Real.mul_rpow (inv_nonneg.mpr hP.le) (B_nonneg ρ hρ _)
  unfold renyiIntegral
  simp_rw [he,ENNReal.ofReal_mul hK]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    physicalRescale_lintegral (fun z=>ENNReal.ofReal ((B ρ z)^α)),
    ←mul_assoc,←ENNReal.ofReal_mul hK]

theorem scaled_power_measurable (ρ:DensitySpectrum m)(α:ℝ)(ha:0≤α):
    Measurable (fun z=>(scaledB ρ z)^α):=
  (Real.continuous_rpow_const ha).measurable.comp (scaledB_measurable ρ)

theorem scaled_power_integrable (ρ:DensitySpectrum m)(hρ:WignerPositive ρ)(α:ℝ)
    (ha:1≤α)(hb:α≤2):Integrable (fun z=>(scaledB ρ z)^α) ν:=by
  apply ((scaledB_integrable ρ hρ).add (scaledB_sq_integrable ρ)).mono'
    ((scaled_power_measurable ρ α (by linarith)).aestronglyMeasurable)
  exact Eventually.of_forall fun z=>by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (scaledB_nonneg ρ hρ z) _)]
    exact rpow_le_linear_sq (scaledB_nonneg ρ hρ z) ha hb

def hellProfile (ρ:DensitySpectrum m)(z:Phase m):ℝ:=coeffK ρ*hellTerm (scaledB ρ z)
def affinity (ρ:DensitySpectrum m)(α:ℝ):ℝ:=coeffK ρ*(∫ z,(scaledB ρ z)^α)
def renyiFactor (ρ:DensitySpectrum m)(α:ℝ):ℝ:=
  (((Real.pi^m)⁻¹*coeffC ρ)^α*(Real.pi^m/M m))/coeffK ρ

theorem hellProfile_nonneg (ρ:DensitySpectrum m)(hρ:WignerPositive ρ)(z:Phase m):
    0≤hellProfile ρ z:=mul_nonneg (k_pos ρ).le (sq_nonneg _)

theorem hellProfile_integrable (ρ:DensitySpectrum m)(hρ:WignerPositive ρ):
    Integrable (hellProfile ρ) ν:=by
  unfold hellProfile
  simp_rw [hellTerm_rpow (scaledB_nonneg ρ hρ _)]
  exact (((scaledB_integrable ρ hρ).add (scaledB_sq_integrable ρ)).sub
    ((scaled_power_integrable ρ hρ (3/2) (by norm_num) (by norm_num)).const_mul 2)).const_mul _

theorem affinity_nonneg (ρ:DensitySpectrum m)(hρ:WignerPositive ρ)(α:ℝ):0≤affinity ρ α:=
  mul_nonneg (k_pos ρ).le (integral_nonneg fun z=>Real.rpow_nonneg (scaledB_nonneg ρ hρ z) _)

theorem renyiFactor_pos (ρ:DensitySpectrum m)(α:ℝ):0<renyiFactor ρ α:=by
  unfold renyiFactor
  exact div_pos (mul_pos (Real.rpow_pos_of_pos (mul_pos (inv_pos.mpr (pow_pos Real.pi_pos _)) (c_pos ρ)) _)
    (div_pos (pow_pos Real.pi_pos _) (M_pos m))) (k_pos ρ)

theorem renyi_affinity_identity (ρ:DensitySpectrum m)(hρ:WignerPositive ρ)(α:ℝ)
    (ha:1≤α)(hb:α≤2):
    renyiIntegral ρ α=ENNReal.ofReal (renyiFactor ρ α*affinity ρ α):=by
  let P:ℝ:=Real.pi^m
  have hp:0<P:=by unfold P;positivity
  let c:=coeffC ρ
  let k:=coeffK ρ
  let Z:=scaledB ρ
  have hc:0<c:=c_pos ρ
  have hk:0<k:=k_pos ρ
  have hZ:∀z,0≤Z z:=scaledB_nonneg ρ hρ
  have he(z:Phase m):B ρ z=c*Z z:=by
    unfold Z c scaledB
    field_simp [(c_pos ρ).ne']
  rw [renyi_rescaled ρ hρ α]
  simp_rw [he,Real.mul_rpow hc.le (hZ _),ENNReal.ofReal_mul (Real.rpow_nonneg hc.le _)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hi:=scaled_power_integrable ρ hρ α ha hb
  have hA:0≤(P⁻¹)^α*(P/M m):=mul_nonneg (Real.rpow_nonneg (inv_nonneg.mpr hp.le) _)
    (div_nonneg hp.le (M_pos m).le)
  have hAB:0≤((P⁻¹)^α*(P/M m))*c^α:=mul_nonneg hA (Real.rpow_nonneg hc.le _)
  rw [←ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun z=>Real.rpow_nonneg (hZ z) _),
    ←mul_assoc,←ENNReal.ofReal_mul hA,←ENNReal.ofReal_mul hAB]
  congr 1
  unfold renyiFactor affinity
  change ((P⁻¹)^α*(P/M m)*c^α)*(∫ z,(Z z)^α)=
    ((P⁻¹*c)^α*(P/M m)/k)*(k*(∫ z,(Z z)^α))
  rw [Real.mul_rpow (inv_nonneg.mpr hp.le) hc.le]
  field_simp [hk.ne']
  <;> ring

theorem renyiFactor_log (ρ:DensitySpectrum m)(α:ℝ):
    Real.log (renyiFactor ρ α)=(1-α)*((m:ℝ)*Real.log (2*Real.pi)-Real.log (purity ρ)):=by
  let P:ℝ:=Real.pi^m
  let C:=coeffC ρ
  let K:=coeffK ρ
  have hp:0<P:=by unfold P;positivity
  have hc:0<C:=c_pos ρ
  have hk:0<K:=k_pos ρ
  have hM:=M_pos m
  have ht:=purity_pos ρ
  have hcLog:Real.log C=Real.log (purity ρ)-Real.log (M m):=
    Real.log_div ht.ne' hM.ne'
  have hkLog:Real.log K=Real.log (purity ρ)-2*Real.log (M m):=by
    unfold K coeffK
    rw [Real.log_div ht.ne' (pow_ne_zero _ hM.ne'),Real.log_pow]
    norm_num
  have hPLog:Real.log P=(m:ℝ)*Real.log Real.pi:=by unfold P;rw [Real.log_pow]
  have hMLog:Real.log (M m)=(m:ℝ)*Real.log 2:=by unfold M;rw [Real.log_pow]
  have hX:0<P⁻¹*C:=mul_pos (inv_pos.mpr hp) hc
  have hY:0<P/M m:=div_pos hp hM
  unfold renyiFactor
  change Real.log (((P⁻¹*C)^α*(P/M m))/K)=_
  rw [Real.log_div (mul_ne_zero (Real.rpow_pos_of_pos hX _).ne' hY.ne') hk.ne',
    Real.log_mul (Real.rpow_pos_of_pos hX _).ne' hY.ne',
    Real.log_rpow hX,Real.log_mul (inv_ne_zero hp.ne') hc.ne',Real.log_inv,
    Real.log_div hp.ne' hM.ne',hcLog,hkLog,hPLog,hMLog,
    Real.log_mul (by norm_num : (2:ℝ)≠0) Real.pi_ne_zero]
  ring

theorem affinity_deficit_integral (ρ:DensitySpectrum m)(hρ:WignerPositive ρ)(α:ℝ)
    (ha:1<α)(hb:α<2):
    min (α-1) (2-α)*(∫ z,hellProfile ρ z)≤1-affinity ρ α:=by
  let x:=scaledB ρ
  let k:=coeffK ρ
  have hx:Integrable x ν:=scaledB_integrable ρ hρ
  have hx2:Integrable (fun z=>(x z)^2) ν:=scaledB_sq_integrable ρ
  have hα:Integrable (fun z=>(x z)^α) ν:=scaled_power_integrable ρ hρ α ha.le hb.le
  have hI:Integrable (fun z=>k*((2-α)*x z+(α-1)*(x z)^2-(x z)^α)) ν:=
    (((hx.const_mul (2-α)).add (hx2.const_mul (α-1))).sub hα).const_mul _
  have hJ:Integrable (fun z=>min (α-1) (2-α)*hellProfile ρ z) ν:=
    (hellProfile_integrable ρ hρ).const_mul _
  have hpt(z:Phase m):min (α-1) (2-α)*hellProfile ρ z≤
      k*((2-α)*x z+(α-1)*(x z)^2-(x z)^α):=by
    have h:=mul_le_mul_of_nonneg_left (renyi_point_deficit (scaledB_nonneg ρ hρ z) ha hb)
      (k_pos ρ).le
    simpa [hellProfile,x,k,mul_assoc,mul_left_comm,mul_comm] using h
  have h:=integral_mono hJ hI hpt
  rw [integral_const_mul,integral_const_mul] at h
  have h1:Integrable (fun z=>(2-α)*x z) ν:=hx.const_mul _
  have h2:Integrable (fun z=>(α-1)*(x z)^2) ν:=hx2.const_mul _
  have hs:Integrable (fun z=>(2-α)*x z+(α-1)*(x z)^2) ν:=h1.add h2
  rw [integral_sub hs hα,integral_add h1 h2,integral_const_mul,integral_const_mul] at h
  change min (α-1) (2-α)*(∫ z,hellProfile ρ z)≤
    k*((2-α)*(∫ z,x z)+(α-1)*(∫ z,(x z)^2)-(∫ z,(x z)^α)) at h
  have hm:∫ z,x z=k⁻¹:=scaledB_mass ρ hρ
  have hm2:∫ z,(x z)^2=k⁻¹:=scaledB_sq_mass ρ
  rw [hm,hm2] at h
  have hk:0<k:=k_pos ρ
  have hEq:k*((2-α)*k⁻¹+(α-1)*k⁻¹-(∫ z,(x z)^α))=1-affinity ρ α:=by
    unfold affinity
    change _=1-k*(∫ z,(x z)^α)
    field_simp [hk.ne'] <;> ring
  rwa [hEq] at h

end
end F16
