module
public import ClarisseII2GeneralOptimize

@[expose] public section
open Finset Matrix Complex PPTBoundary QubitCollar SchmidtTwo SchmidtK ClarisseK2 Set
open scoped BigOperators ComplexConjugate ComplexOrder Topology
namespace ClarisseII2All
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.style.haveILetI false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4000
variable {J:Type*}[Fintype J][DecidableEq J]

theorem normalized_nonzero(a:J→ℝ)(ha:(∑i,a i^2)=1):a≠0:=by
  intro h
  rw [h] at ha
  simp at ha

theorem selected_max_exact(k:ℕ)(hk:2≤k)(b a:J→ℝ)(lam:ℝ)
    (ha:∀i,0≤a i)(hn:a≠0)
    (hopt:numerator k b a=lam*denominator k a)
    (hglobal:∀z:J→ℝ,(∀i,0≤z i)→numerator k b z≤lam*denominator k z):
    conjecturedBound k b=lam:=by
  have sqp:0<∑i,a i^2:=square_sum_pos a hn
  let r:=Real.sqrt (∑i,a i^2)
  have rp:0<r:=Real.sqrt_pos_of_pos sqp
  have rs:r^2=∑i,a i^2:=Real.sq_sqrt sqp.le
  let z:J→ℝ:=fun i=>r⁻¹*a i
  have z0(i:J):0≤z i:=mul_nonneg (inv_nonneg.mpr rp.le) (ha i)
  have zs:(∑i,z i^2)=1:=by
    simp only [z,mul_pow,←Finset.mul_sum,←rs]
    field_simp [rp.ne']
  have ze:numerator k b z=lam*denominator k z:=by
    dsimp [z]
    rw [numerator_scale,denominator_scale,hopt]
    ring
  have mem:lam∈candidateRatios k b:=by
    refine ⟨z,z0,zs,?_⟩
    exact (eq_div_iff (denominator_pos k hk z z0 (normalized_nonzero z zs)).ne').2 ze.symm
  have upper:∀x∈candidateRatios k b,x≤lam:=by
    intro x hx
    obtain ⟨t,ht,hts,rfl⟩:=hx
    exact (div_le_iff₀ (denominator_pos k hk t ht (normalized_nonzero t hts))).2 (hglobal t ht)
  unfold conjecturedBound
  exact le_antisymm (csSup_le ⟨lam,mem⟩ upper) (le_csSup ⟨lam,upper⟩ mem)

theorem diag_mass(b:J→ℝ):mass (diagVec b)=∑i,b i^2:=by
  rw [mass,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single i]
  · rw [diagVec_diag]
    simp [Complex.normSq_apply,pow_two]
  · intro j _ hj
    rw [diagVec_offdiag _ _ hj.symm,normSq_zero]
  · simp

theorem rho_psd(b:J→ℝ):(rho b).PosSemidef:=Matrix.posSemidef_vecMulVec_self_star _
theorem rho_trace(b:J→ℝ)(hn:(∑i,b i^2)=1):(rho b).trace=1:=by
  rw [rho,trace_dyad,linf_mass,diag_mass,hn,Complex.ofReal_one]

theorem feasible_closed [Nonempty J](k:ℕ)(hk:1≤k)(b:J→ℝ):
    IsClosed (feasibleNoise k b):=by
  have h:feasibleNoise k b=Set.Ici 0 ∩ (noise b) ⁻¹' {X:State J|radialConeK k X}:=by
    ext e
    simp only [feasibleNoise,Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_Ici,Set.mem_preimage,
      radial_iff_SNk hk]
  rw [h]
  exact isClosed_Ici.inter ((radialK_closed k).preimage (by unfold noise;fun_prop))

theorem noise_fourteenth(k:ℕ)(hk:2≤k)(b:J→ℝ)(hn:(∑i,b i^2)=1):
    (1/14:ℝ)∈feasibleNoise k b:=by
  have h:=clarisse_schmidt_two_white_noise (rho b) (rho_psd b) (rho_trace b hn) 14
    (by norm_num) le_rfl
  have h3:=SNk_mono hk (SNk_smul h (1/14) (by norm_num))
  refine ⟨by norm_num,?_⟩
  rw [smul_add,smul_smul] at h3
  norm_num at h3
  simpa [noise,add_comm] using h3

theorem noise_upward [Nonempty J](k:ℕ)(hk:2≤k)(b:J→ℝ){e f:ℝ}
    (he:e∈feasibleNoise k b)(hef:e≤f):f∈feasibleNoise k b:=by
  have hk1:1≤k:=by omega
  have e0:0≤e:=he.1
  have hId:schmidtK k ((f-e) • (1:State J)):=
    SNk_smul (SNk_mono hk SN2_one) _ (sub_nonneg.mpr hef)
  have hsum:schmidtK k ((rho b+e • (1:State J))+(f-e) • (1:State J)):=
    (radial_iff_SNk hk1 _).1 (radialK_add hk1
      ((radial_iff_SNk hk1 _).2 he.2)
      ((radial_iff_SNk hk1 _).2 hId))
  refine ⟨e0.trans hef,?_⟩
  rw [add_assoc,←add_smul,show e+(f-e)=f by ring] at hsum
  exact hsum

theorem robustness_strict [Nonempty J](k:ℕ)(hk:2≤k)(b:J→ℝ)
    (bn:(∑i,b i^2)=1)(lam:ℝ)(hne:¬schmidtK k (noise b lam)):
    lam<randomRobust k b:=by
  have hinf:randomRobust k b∈feasibleNoise k b:=by
    unfold randomRobust
    exact (feasible_closed k (by omega) b).csInf_mem
      ⟨1/14,noise_fourteenth k hk b bn⟩ ⟨0,fun e he=>he.1⟩
  by_contra! h
  exact hne (noise_upward k hk b hinf h).2

#print axioms selected_max_exact
#print axioms robustness_strict
end
end ClarisseII2All
