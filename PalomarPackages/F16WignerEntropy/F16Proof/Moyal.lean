module
public import F16Proof.FourierBridge

@[expose] public section
/-! Source-only Moyal bridge, arbitrary complex L² waves, no finite-rank
wavefunction or energy restriction. Key use of Fubini is ordinary L²
slice Plancherel, with the physical Jacobian proved by shears. -/
namespace F16
noncomputable section
open MeasureTheory Complex FourierTransform Filter Set
open scoped BigOperators ENNReal FourierTransform ComplexConjugate
  RealInnerProductSpace ComplexInnerProductSpace
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

variable {m:ℕ}
local notation "μ" => (volume : Measure (Pos m))
local notation "ν" => (volume : Measure (Phase m))

theorem kernel_measurable {f g:Wave m} (hf:Measurable f) (hg:Measurable g) :
    Measurable (fun z:Pos m×Pos m => kernel f g z.1 z.2) := by
  unfold kernel
  have hq : Measurable (fun z:Pos m×Pos m=>(1/2:ℝ) • z.1) :=
    (continuous_fst.const_smul (1/2:ℝ)).measurable
  exact (continuous_star.measurable.comp (hf.comp (hq.add measurable_snd))).mul
    (hg.comp (hq.sub measurable_snd))

theorem kernel_sq_integrable {f g:Wave m} (hfm:MemLp f 2 μ) (hgm:MemLp g 2 μ) :
    Integrable (fun z:Pos m×Pos m=>‖kernel f g z.1 z.2‖^2) (Measure.prod μ μ) := by
  have hf2 := (memLp_two_iff_integrable_sq_norm hfm.aestronglyMeasurable).mp hfm
  have hg2 := (memLp_two_iff_integrable_sq_norm hgm.aestronglyMeasurable).mp hgm
  have ht := hf2.mul_prod hg2
  have h := (crossCoordinates_preserving m).integrable_comp_of_integrable ht
  simpa [Function.comp_def,crossCoordinates,kernel,norm_mul,norm_star,mul_pow] using h

theorem kernel_sq_norm {f g:Wave m} (hfm:MemLp f 2 μ) (hgm:MemLp g 2 μ) :
    (∫ z:Pos m×Pos m,‖kernel f g z.1 z.2‖^2 ∂(Measure.prod μ μ)) =
      waveSq f*waveSq g := by
  let F (z:Pos m×Pos m):ℝ:=‖f z.1‖^2*‖g z.2‖^2
  have he : (fun z:Pos m×Pos m=>‖kernel f g z.1 z.2‖^2) =
    F ∘ (crossCoordinates m) := by
    funext z
    simp [F,kernel,crossCoordinates,Function.comp_def,norm_mul,norm_star,mul_pow]
  rw [he]
  calc
    _ = ∫ z:Pos m×Pos m,F z ∂(Measure.prod μ μ) :=
      (crossCoordinates_preserving m).integral_comp' F
    _ = _ := integral_prod_mul (fun x:Pos m=>‖f x‖^2) (fun y:Pos m=>‖g y‖^2)

/-- For a.e. q the actual u-slice lies in L²; every q lies in L¹. -/
theorem kernel_memLp_ae {f g:Wave m} (hf:Measurable f) (hg:Measurable g)
    (hfm:MemLp f 2 μ) (hgm:MemLp g 2 μ) :
    ∀ᵐ q ∂μ, MemLp (kernel f g q) 2 μ := by
  filter_upwards [(kernel_sq_integrable hfm hgm).prod_right_ae] with q hq
  apply (memLp_two_iff_integrable_sq_norm
    (show AEStronglyMeasurable (kernel f g q) μ from
      ((kernel_measurable hf hg).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)).mpr
  exact hq

theorem amp_pair_sq_integrable {f g:Wave m} (hf:Measurable f) (hg:Measurable g)
    (hfm:MemLp f 2 μ) (hgm:MemLp g 2 μ) :
    Integrable (fun z:Pos m×Pos m=>‖amp f g (phasePair z.1 z.2)‖^2) (Measure.prod μ μ) := by
  have hm : AEStronglyMeasurable
      (fun z:Pos m×Pos m=>‖amp f g (phasePair z.1 z.2)‖^2) (Measure.prod μ μ) := by
    apply Measurable.aestronglyMeasurable
    exact ((amp_measurable hf hg).comp
      (MeasurableEquiv.toLp 2 (Pos m×Pos m)).measurable).norm.pow_const 2
  have hk := kernel_sq_integrable hfm hgm
  have hk2 := kernel_memLp_ae hf hg hfm hgm
  apply (integrable_prod_iff hm).mpr
  constructor
  · filter_upwards [hk2] with q hq
    have ha:=inverse_memLp_two (kernel_integrable hf hg hfm hgm q) hq
    have h := (memLp_two_iff_integrable_sq_norm ha.aestronglyMeasurable).mp ha
    simpa only [amp_fourierInv,phasePair,WithLp.toLp_fst,WithLp.toLp_snd] using h
  · refine hk.integral_norm_prod_left.congr ?_
    filter_upwards [hk2] with q hq
    simp only [Real.norm_eq_abs,abs_pow,abs_norm,amp_fourierInv,
      phasePair,WithLp.toLp_fst,WithLp.toLp_snd]
    exact (inverse_plancherel_sq (kernel_integrable hf hg hfm hgm q) hq).symm

theorem amp_memLp {f g:Wave m} (hf:Measurable f) (hg:Measurable g)
    (hfm:MemLp f 2 μ) (hgm:MemLp g 2 μ) : MemLp (amp f g) 2 ν := by
  have hm : AEStronglyMeasurable (amp f g) ν := (amp_measurable hf hg).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  have hmp := WithLp.volume_preserving_toLp (Pos m) (Pos m)
  have hmeas : AEStronglyMeasurable (fun z:Phase m=>‖amp f g z‖^2) ν :=
    (amp_measurable hf hg).norm.pow_const 2 |>.aestronglyMeasurable
  apply (hmp.integrable_comp hmeas).mp
  exact amp_pair_sq_integrable hf hg hfm hgm

theorem amp_norm_sq {f g:Wave m} (hf:Measurable f) (hg:Measurable g)
    (hfm:MemLp f 2 μ) (hgm:MemLp g 2 μ) :
    (∫ z:Phase m,‖amp f g z‖^2)=waveSq f*waveSq g := by
  have hmp := WithLp.volume_preserving_toLp (Pos m) (Pos m)
  have hA := amp_pair_sq_integrable hf hg hfm hgm
  have hK := kernel_sq_integrable hfm hgm
  have hk2 := kernel_memLp_ae hf hg hfm hgm
  calc
    _ = ∫ z:Pos m×Pos m,‖amp f g (phasePair z.1 z.2)‖^2 ∂(Measure.prod μ μ) := by
      exact (hmp.integral_comp (MeasurableEquiv.toLp 2 (Pos m×Pos m)).measurableEmbedding _).symm
    _ = ∫ q:Pos m,∫ p:Pos m,‖amp f g (phasePair q p)‖^2 := integral_prod _ hA
    _ = ∫ q:Pos m,∫ u:Pos m,‖kernel f g q u‖^2 := by
      apply integral_congr_ae
      filter_upwards [hk2] with q hq
      simp only [amp_fourierInv,phasePair,WithLp.toLp_fst,WithLp.toLp_snd]
      exact inverse_plancherel_sq (kernel_integrable hf hg hfm hgm q) hq
    _ = ∫ z:Pos m×Pos m,‖kernel f g z.1 z.2‖^2 ∂(Measure.prod μ μ) :=
      (integral_prod _ hK).symm
    _ = _ := kernel_sq_norm hfm hgm

theorem memLp_star {X:Type*} [MeasurableSpace X] {μX:Measure X}
    {f:X→ℂ} (hf:MemLp f 2 μX) : MemLp (fun x=>star (f x)) 2 μX :=
  hf.congr_norm hf.aestronglyMeasurable.star (Eventually.of_forall fun x=>by simp)

theorem kernel_joint_memLp {f g:Wave m} (hf:Measurable f) (hg:Measurable g)
    (hfm:MemLp f 2 μ) (hgm:MemLp g 2 μ) :
    MemLp (fun z:Pos m×Pos m=>kernel f g z.1 z.2) 2 (Measure.prod μ μ) :=
  (memLp_two_iff_integrable_sq_norm (kernel_measurable hf hg).aestronglyMeasurable).mpr
    (kernel_sq_integrable hfm hgm)

/-- Full sesquilinear Moyal identity. The physical cross transform is
conjugate-linear in f, linear in g. -/
theorem moyal {f g f' g':Wave m}
    (hf:Measurable f) (hg:Measurable g) (hf':Measurable f') (hg':Measurable g')
    (hfm:MemLp f 2 μ) (hgm:MemLp g 2 μ) (hfm':MemLp f' 2 μ) (hgm':MemLp g' 2 μ) :
    (∫ z:Phase m,star (amp f g z)*amp f' g' z) =
      waveInner f' f*waveInner g g' := by
  have hmp := WithLp.volume_preserving_toLp (Pos m) (Pos m)
  have hA : Integrable (fun z:Phase m=>star (amp f g z)*amp f' g' z) ν :=
    (memLp_star (amp_memLp hf hg hfm hgm)).integrable_mul
      (amp_memLp hf' hg' hfm' hgm')
  have hAp := hmp.integrable_comp_of_integrable hA
  have hfp := kernel_joint_memLp hf hg hfm hgm
  have hgp := kernel_joint_memLp hf' hg' hfm' hgm'
  have hK : Integrable (fun z:Pos m×Pos m=>star (kernel f g z.1 z.2)*kernel f' g' z.1 z.2)
      (Measure.prod μ μ) := (memLp_star hfp).integrable_mul hgp
  let F (z:Pos m×Pos m) : ℂ := (star (f' z.1)*f z.1)*(star (g z.2)*g' z.2)
  have hEq : (fun z:Pos m×Pos m=>star (kernel f g z.1 z.2)*kernel f' g' z.1 z.2)
      = F ∘ (crossCoordinates m) := by
    funext z
    change star (kernel f g z.1 z.2)*kernel f' g' z.1 z.2 =
      (star (f' ((1/2:ℝ) • z.1+z.2))*f ((1/2:ℝ) • z.1+z.2))*
      (star (g ((1/2:ℝ) • z.1-z.2))*g' ((1/2:ℝ) • z.1-z.2))
    simp only [kernel,star_mul,star_star]
    ring
  calc
    _ = ∫ z:Pos m×Pos m,star (amp f g (phasePair z.1 z.2))*amp f' g' (phasePair z.1 z.2)
        ∂(Measure.prod μ μ) := by
      exact (hmp.integral_comp (MeasurableEquiv.toLp 2 (Pos m×Pos m)).measurableEmbedding _).symm
    _ = ∫ q:Pos m,∫ p:Pos m,star (amp f g (phasePair q p))*amp f' g' (phasePair q p) :=
      integral_prod _ hAp
    _ = ∫ q:Pos m,∫ u:Pos m,star (kernel f g q u)*kernel f' g' q u := by
      apply integral_congr_ae
      filter_upwards [kernel_memLp_ae hf hg hfm hgm,
        kernel_memLp_ae hf' hg' hfm' hgm'] with q hq hq'
      simp only [amp_fourierInv,phasePair,WithLp.toLp_fst,WithLp.toLp_snd]
      exact inverse_plancherel (kernel_integrable hf hg hfm hgm q)
        (kernel_integrable hf' hg' hfm' hgm' q) hq hq'
    _ = ∫ z:Pos m×Pos m,star (kernel f g z.1 z.2)*kernel f' g' z.1 z.2 ∂(Measure.prod μ μ) :=
      (integral_prod _ hK).symm
    _ = ∫ z:Pos m×Pos m,F z ∂(Measure.prod μ μ) := by
      rw [hEq]
      exact (crossCoordinates_preserving m).integral_comp' F
    _ = _ := by
      change (∫ z:Pos m×Pos m,(star (f' z.1)*f z.1)*(star (g z.2)*g' z.2) ∂(Measure.prod μ μ))=
        (∫ x:Pos m,star (f' x)*f x)*(∫ y:Pos m,star (g y)*g' y)
      exact integral_prod_mul (fun x:Pos m=>star (f' x)*f x)
        (fun y:Pos m=>star (g y)*g' y)

/-- Raw spectral pure Wigner functions are orthonormal in real L². -/
theorem spectral_amp_orthogonal (ρ:DensitySpectrum m) (i j:ℕ) :
    (∫ z:Phase m,pureAmp (ρ.wave i) z*pureAmp (ρ.wave j) z) =
      if i=j then 1 else 0 := by
  have hre (f:Wave m) (z:Phase m): amp f f z=(pureAmp f z:ℂ) := by
    apply Complex.ext
    · rfl
    · simp [amp_self_real]
  have h := moyal (ρ.wave_meas i) (ρ.wave_meas i) (ρ.wave_meas j) (ρ.wave_meas j)
    (ρ.wave_mem i) (ρ.wave_mem i) (ρ.wave_mem j) (ρ.wave_mem j)
  by_cases hij:i=j
  · subst j
    calc
      _ = ∫ z:Phase m,‖amp (ρ.wave i) (ρ.wave i) z‖^2 := by
        apply integral_congr_ae
        exact Eventually.of_forall fun z=>by
          change pureAmp (ρ.wave i) z*pureAmp (ρ.wave i) z=‖amp (ρ.wave i) (ρ.wave i) z‖^2
          rw [hre]
          simp [sq_abs,pow_two]
      _ = _ := by rw [amp_norm_sq (ρ.wave_meas i) (ρ.wave_meas i)
        (ρ.wave_mem i) (ρ.wave_mem i),ρ.wave_sq]; norm_num
  · rw [ρ.wave_orthogonal i j hij,ρ.wave_orthogonal j i (Ne.symm hij),mul_zero] at h
    simp_rw [hre,Complex.star_def,Complex.conj_ofReal,←Complex.ofReal_mul,integral_complex_ofReal] at h
    have hreal := congrArg Complex.re h
    simpa [hij] using hreal

end
end F16
