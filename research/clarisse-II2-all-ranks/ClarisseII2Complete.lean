module
public import ClarisseII2Physical

@[expose] public section
open Finset Matrix Complex PPTBoundary QubitCollar SchmidtTwo SchmidtK ClarisseK2 Set
open scoped BigOperators ComplexConjugate ComplexOrder Topology
namespace ClarisseII2
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.style.haveILetI false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

theorem witness_trace_eq(a:Fin 4→ℝ)(X:State):
    (diagonalWitness a * X).trace.re=traceGap a X:=by
  rw [diagonalWitness,Matrix.sub_mul,Matrix.smul_mul,Matrix.trace_sub,Matrix.trace_smul,
    Complex.sub_re,Complex.smul_re,smul_eq_mul,traceGap_apply]
  have e1:(diagonal (fun p:Fin 4×Fin 4=>((a p.1*a p.2:ℝ):ℂ))*X).trace.re=
      ∑p:Fin 4×Fin 4,a p.1*a p.2*(X p p).re:=by
    unfold Matrix.trace
    rw [Complex.re_sum]
    apply sum_congr rfl
    intro p _
    rw [Matrix.diag_apply,Matrix.diagonal_mul]
    simp [Complex.mul_re]
  rw [e1,Matrix.trace_mul_comm,trace_mul_d]
  have e2:(ses X (diagVec a) (diagVec a)).re=
      ∑i:Fin 4,∑j:Fin 4,a i*a j*(X (i,i) (j,j)).re:=by
    unfold ses
    simp only [dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Complex.re_sum,Pi.star_apply,Complex.star_def]
    apply sum_congr rfl
    intro i _
    rw [sum_eq_single i]
    · rw [diagVec_diag,Complex.conj_ofReal]
      simp_rw [Finset.mul_sum,Complex.re_sum]
      apply sum_congr rfl
      intro j _
      rw [sum_eq_single j]
      · rw [diagVec_diag]
        simp [Complex.mul_re]
        ring
      · intro l _ hl
        rw [diagVec_offdiag _ _ hl.symm,mul_zero,mul_zero,Complex.zero_re]
      · simp
    · intro j _ hj
      rw [diagVec_offdiag _ _ hj.symm,map_zero,zero_mul,Complex.zero_re]
    · simp
  rw [e2]

theorem witness_block_positive(a:Fin 4→ℝ)(ha:∀i,0≤a i):
    kBP 3 (diagonalWitness a):=by
  intro z hz
  rw [←trace_mul_d,witness_trace_eq]
  exact gap_ray_nonneg a ha hz

/-- A physical positive trace-one pure state and exact white-noise
level not detected by any member of Clarisse's proposed family but
detected by another genuine Schmidt-number witness. -/
theorem clarisse_II2_witness_counterexample:
    noiseRho.PosSemidef∧noiseRho.trace=1∧0<optimalL∧
    (∀a:Fin 4→ℝ,(∀i,0≤a i)→
      kBP 3 (diagonalWitness a)∧
      (diagonalWitness a*counterState).trace.re≥0)∧
    ¬schmidtK 3 counterState∧
    ∃W:State,W.IsHermitian∧kBP 3 W∧(W*counterState).trace.re<0:=by
  refine ⟨counter_rho_psd,counter_rho_trace,lambda_range.1,?_,counter_not_SN3,?_⟩
  · intro a ha
    exact ⟨witness_block_positive a ha,by rw [witness_trace_eq];exact all_filters_nonneg a⟩
  · exact strict_kBP_separator (by decide) counter_state_psd.isHermitian counter_not_SN3

theorem denominator_pos(a:Fin 4→ℝ)(ha:∀i,0≤a i)(hn:(∑i,a i^2)=1):
    0<filtDenominator a:=by
  have h:=Finset.sum_sq_le_sq_sum_of_nonneg (s:=univ) (f:=a) (fun i _=>ha i)
  unfold filtDenominator
  linarith

theorem normalized_optimum:
    optimalL∈candidateRatios:=by
  let s:=Real.sqrt (2*optimalT^2+2)
  have ss:s^2=2*optimalT^2+2:=Real.sq_sqrt (by positivity)
  have sp:0<s:=Real.sqrt_pos.2 (by positivity)
  let a:Fin 4→ℝ:=fun i=>filterWeights i/s
  have aa:∀i,0≤a i:=fun i=>div_nonneg (filterWeights_pos i).le sp.le
  have an:(∑i:Fin 4,a i^2)=1:=by
    norm_num [a,filterWeights,Fin.sum_univ_four]
    field_simp [sp.ne']
    linear_combination -ss
  have aa0:filtNumerator a=optimalL*filtDenominator a:=by
    have h:=square_fact a
    have e:(((a 0+a 1)/2)-optimalT*((a 2+a 3)/2))=0:=by
      norm_num [a,filterWeights]
      ring
    have e01:a 0-a 1=0:=by norm_num [a,filterWeights]
    have e23:a 2-a 3=0:=by norm_num [a,filterWeights]
    rw [e,e01,e23] at h
    norm_num at h
    linarith
  refine ⟨a,aa,an,?_⟩
  exact (eq_div_iff (denominator_pos a aa an).ne').2 aa0.symm

theorem exact_conjectured_bound:conjecturedBound=optimalL:=by
  have hupper:∀r∈candidateRatios,r≤optimalL:=by
    intro r hr
    obtain ⟨a,ha,hn,rfl⟩:=hr
    exact (div_le_iff₀ (denominator_pos a ha hn)).2 (global_bound a)
  have hnon:candidateRatios.Nonempty:=⟨optimalL,normalized_optimum⟩
  unfold conjecturedBound
  exact le_antisymm (csSup_le hnon hupper) (le_csSup ⟨optimalL,hupper⟩ normalized_optimum)

theorem feasible_closed: IsClosed (feasibleNoise 3 noiseRho):=by
  have h:feasibleNoise 3 noiseRho=
      Set.Ici 0 ∩ (fun e:ℝ=>noiseRho+e • (1:State)) ⁻¹' {X:State|radialConeK 3 X}:=by
    ext e
    simp only [feasibleNoise,Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_Ici,Set.mem_preimage,
      radial_iff_SNk (by decide :1≤(3:ℕ))]
  rw [h]
  exact isClosed_Ici.inter ((radialK_closed 3).preimage (by fun_prop))

theorem noise_fourteenth:(1/14:ℝ)∈feasibleNoise 3 noiseRho:=by
  have h:=clarisse_schmidt_two_white_noise noiseRho counter_rho_psd counter_rho_trace 14 (by norm_num) le_rfl
  have h3:=SNk_mono (by decide :2≤(3:ℕ)) (SNk_smul h (1/14) (by norm_num))
  refine ⟨by norm_num,?_⟩
  rw [smul_add,smul_smul] at h3
  norm_num at h3
  simpa [add_comm] using h3

theorem noise_upward {e f:ℝ}(he:e∈feasibleNoise 3 noiseRho)(hef:e≤f):
    f∈feasibleNoise 3 noiseRho:=by
  have e0:0≤e:=he.1
  have hId:schmidtK 3 ((f-e) • (1:State)):=
    SNk_smul (SNk_mono (by decide :2≤(3:ℕ)) SN2_one) _ (sub_nonneg.mpr hef)
  have hsum:schmidtK 3 ((noiseRho+e • (1:State))+(f-e) • (1:State)):=
    (radial_iff_SNk (by decide) _).1 (radialK_add (by decide)
      ((radial_iff_SNk (by decide) _).2 he.2)
      ((radial_iff_SNk (by decide) _).2 hId))
  refine ⟨e0.trans hef,?_⟩
  rw [add_assoc,←add_smul,show e+(f-e)=f by ring] at hsum
  exact hsum

theorem inf_attains:randomRobust 3 noiseRho∈feasibleNoise 3 noiseRho:=by
  unfold randomRobust
  exact feasible_closed.csInf_mem ⟨1/14,noise_fourteenth⟩ ⟨0,fun e he=>he.1⟩

theorem robustness_gt:optimalL<randomRobust 3 noiseRho:=by
  by_contra! h
  have e:=noise_upward inf_attains h
  exact counter_not_SN3 e.2

theorem robustness_upper:randomRobust 3 noiseRho≤1/14:=by
  unfold randomRobust
  exact csInf_le ⟨0,fun e he=>he.1⟩ noise_fourteenth

theorem lambda_lower:6/365<optimalL:=by
  have h:=t_range
  have den:0<5*(6+5*optimalT):=by linarith [h.1]
  unfold optimalL
  apply (lt_div_iff₀ den).2
  linarith [h.2]

/-- Full disproof of the intended optimality equality in Conjecture II.2.
The right strict inequality additionally excludes the factor sixteen in
the printed 4-by-4 formula, without using that typo to refute the claim. -/
theorem clarisse_conjecture_II2_false:
    conjecturedBound<randomRobust 3 noiseRho∧
    randomRobust 3 noiseRho<16*conjecturedBound:=by
  rw [exact_conjectured_bound]
  exact ⟨robustness_gt,robustness_upper.trans_lt (by linarith [lambda_lower])⟩

#print axioms clarisse_conjecture_II2_false
#print axioms clarisse_II2_witness_counterexample
#print axioms exact_conjectured_bound
end
end ClarisseII2
