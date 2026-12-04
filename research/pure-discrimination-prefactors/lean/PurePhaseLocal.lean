module
public import PurePhasePrefix

@[expose] public section
noncomputable section
namespace PurePrefactor
open scoped BigOperators Topology
open Filter Set
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

variable {m:ℕ}[NeZero m]{Γ:Gram m}

/-- Universal lower for every actual horizon-dependent plan, any
phase and any common overlap modulus r strictly between zero and one. -/

theorem phase_local_uniform_lower {r:ℝ}(hm:2≤m)(hr:0<r)(hr1:r<1)
    (hg:unitGram Γ)(hov:∀i j:Fin m,i≠j→‖Γ i j‖=r)
    (hNon:∀N:ℕ,Nonempty (Plan Γ N (uniformPrior m))) {ε:ℝ}(he:0<ε):
    ∃ N0:ℕ,∀ N≥N0,∀ P:Plan Γ N (uniformPrior m),
      target m-ε<total mapError P/r^(2*N) := by
  let Q:=target m
  have hQ:0≤Q:=by unfold Q target;positivity
  obtain ⟨J,hJ⟩:=phase_finite_prefix_target hm hr hr1 hg hov hNon (show 0<ε/2 by positivity)
  let η:ℝ:=ε/(2*(Q+1))
  have hη:0<η:=by dsimp [η];positivity
  obtain ⟨L,hL⟩:=Metric.tendsto_atTop.mp (denominator_tendsto hr.le hr1 m) η hη
  refine ⟨J+L,?_⟩
  intro N hN P
  have hJN:J≤N:=by omega
  have hRem:L≤N-J:=by omega
  obtain ⟨P0,hP0⟩:=prefix_exists P J hJN
  have hC:Q-ε/2<layer C P J/r^(2*J):=by
    rw [←hP0]
    exact hJ P0
  let D:=denominator m (r^(N-J))
  have hD:1≤D:=denominator_ge_one m (pow_nonneg hr.le _)
  have hDclose:D-1<η:=by
    have h:=hL (N-J) hRem
    rw [Real.dist_eq] at h
    change |D-1|<η at h
    rwa [abs_of_nonneg (sub_nonneg.mpr hD)] at h
  have hBound:=actual_prefix_error_lower P (uniform_nonneg m) hg hr.le hov J hJN
  have hDexp:r^(2*N)=r^(2*(N-J))*r^(2*J):=by
    rw [←pow_add]
    congr 1
    omega
  have hscaled:layer C P J/r^(2*J)≤D*(total mapError P/r^(2*N)) := by
    have h:=div_le_div_of_nonneg_right hBound (pow_nonneg hr.le (2*N))
    convert h using 1
    · rw [hDexp]
      field_simp [hr.ne'] <;> ring
    · unfold D
      ring
  by_contra hn
  have hE:total mapError P/r^(2*N)≤Q-ε:=le_of_not_gt hn
  have hmul:=mul_le_mul_of_nonneg_left hE (show 0≤D by linarith)
  have hDloss:Q*(D-1)≤ε/2:=by
    have hh:=mul_le_mul_of_nonneg_left hDclose.le hQ
    have hη1:Q*η≤ε/2:=by
      dsimp [η]
      rw [←mul_div_assoc]
      apply (div_le_iff₀ (by positivity : (0:ℝ)<2*(Q+1))).mpr
      nlinarith [mul_nonneg he.le (show 0≤(1:ℝ) by norm_num)]
    exact hh.trans hη1
  have hδ:ε≤D*ε:=by
    have h:=mul_le_mul_of_nonneg_right hD he.le
    simpa using h
  nlinarith only [hC,hscaled,hmul,hDloss,hδ]

/-- Matching actual adaptive strategy, for all sufficiently large
horizons, with no quantum memory between copies. -/
theorem phase_local_uniform_upper {r:ℝ}(hm:2≤m)(hr:0<r)(hr1:r<1)
    (hre:r≤1/((m-1:ℕ):ℝ))
    (hg:unitGram Γ)(hh:HermGram Γ)(hov:∀i j:Fin m,i≠j→‖Γ i j‖=r) {ε:ℝ}(he:0<ε):
    ∃ N0:ℕ,∀ N≥N0,∃ P:Plan Γ N (uniformPrior m),
      total mapError P/r^(2*N)<target m+ε := by
  obtain ⟨K,hK,H⟩:=phase_uniform_plan_upper hm hr hr1 hre hg hh hov
  let c:=4*K/r^2
  have hc:0≤c:=by dsimp [c];positivity
  have hr2:r^2<1:=by simpa using (sq_lt_sq₀ hr.le (by norm_num : (0:ℝ)≤1)).mpr hr1
  have hlim:Tendsto (fun n:ℕ=>c*(r^2)^n) atTop (𝓝 0):=by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg r) hr2).const_mul c
  obtain ⟨L,hL⟩:=Metric.tendsto_atTop.mp hlim ε he
  refine ⟨L+1,?_⟩
  intro N hN
  let k:=N-1
  have hk:L≤k:=by dsimp [k];omega
  have hN1:N=k+1:=by dsimp [k];omega
  rw [hN1]
  obtain ⟨P,hC,hG⟩:=H k
  have h:=plan_map_terminal_bound P (uniform_nonneg m)
  rw [hC,hG] at h
  have hEr:total mapError P/r^(2*(k+1))≤target m+c*(r^2)^k := by
    apply (div_le_iff₀ (pow_pos hr _)).mpr
    calc
      _≤r^(2*(k+1))*target m+4*(r^(4*k)*K):=h
      _=(target m+c*(r^2)^k)*r^(2*(k+1)):=by
        unfold c
        rw [show 2*(k+1)=2*k+2 by omega,pow_add,
          show 4*k=2*k+2*k by omega,pow_add,←pow_mul]
        field_simp [hr.ne'] <;> ring
  have hsmall:=hL k hk
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg hc (pow_nonneg (sq_nonneg r) _))] at hsmall
  exact ⟨P, hEr.trans_lt (by linarith)⟩


def phaseLocalValues (Γ:Gram m)(r:ℝ)(N:ℕ):Set ℝ :=
  Set.range (fun P:Plan Γ N (uniformPrior m)=>total mapError P/r^(2*N))
def phaseLocalNormalized (Γ:Gram m)(r:ℝ)(N:ℕ):ℝ:=sInf (phaseLocalValues Γ r N)

lemma phaseLocalValues_nonempty
    (hNon:∀N:ℕ,Nonempty (Plan Γ N (uniformPrior m)))(r:ℝ)(N:ℕ):
    (phaseLocalValues Γ r N).Nonempty := by
  obtain ⟨P⟩:=hNon N
  exact ⟨_,⟨P,rfl⟩⟩
lemma phaseLocalValues_bddBelow {r:ℝ}(hr:0<r)(N:ℕ):BddBelow (phaseLocalValues Γ r N) :=
  ⟨0,fun x hx=>by
    obtain ⟨P,rfl⟩:=hx
    exact div_nonneg (total_nonneg P (uniform_nonneg m) (fun q hq=>mapError_nonneg hq)) (by positivity)⟩

/-- The liminf lower in its eventual finite inequality form, which
also permits a divergent local prefactor. -/
theorem phase_local_eventual_lower {r:ℝ}(hm:2≤m)(hr:0<r)(hr1:r<1)
    (hg:unitGram Γ)(hov:∀i j:Fin m,i≠j→‖Γ i j‖=r)
    (hNon:∀N:ℕ,Nonempty (Plan Γ N (uniformPrior m)))
    {ε:ℝ}(he:0<ε):
    ∃ N0:ℕ,∀ N≥N0,target m-ε≤phaseLocalNormalized Γ r N := by
  obtain ⟨J,hJ⟩:=phase_local_uniform_lower hm hr hr1 hg hov hNon he
  refine ⟨J,?_⟩
  intro N hN
  apply le_csInf (phaseLocalValues_nonempty hNon r N)
  intro x hx
  obtain ⟨P,rfl⟩:=hx
  exact (hJ N hN P).le

/-- Phase-independent exact uniform local prefactor whenever
r(m−1)≤1. -/
theorem phase_local_prefactor_limit {r:ℝ}(hm:2≤m)(hr:0<r)(hr1:r<1)
    (hre:r≤1/((m-1:ℕ):ℝ))(hg:unitGram Γ)(hh:HermGram Γ)
    (hov:∀i j:Fin m,i≠j→‖Γ i j‖=r)
    (hNon:∀N:ℕ,Nonempty (Plan Γ N (uniformPrior m))):
    Tendsto (phaseLocalNormalized Γ r) atTop (𝓝 (target m)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε he
  obtain ⟨J,hJ⟩:=phase_local_eventual_lower hm hr hr1 hg hov hNon (show 0<ε/2 by positivity)
  obtain ⟨K,hK⟩:=phase_local_uniform_upper hm hr hr1 hre hg hh hov (show 0<ε/2 by positivity)
  refine ⟨max J K,?_⟩
  intro N hN
  have hlow:=hJ N (le_trans (le_max_left _ _) hN)
  obtain ⟨P,hP⟩:=hK N (le_trans (le_max_right _ _) hN)
  have hup:phaseLocalNormalized Γ r N<target m+ε/2:=
    (csInf_le (phaseLocalValues_bddBelow hr N) ⟨P,rfl⟩).trans_lt hP
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

lemma phasePhysicalLocal_eq {d:ℕ}(ψ:Fin m→Hilbert d)(r:ℝ):
    physicalLocalNormalized ψ r=phaseLocalNormalized (actualGram ψ) r :=rfl

#print axioms phase_local_eventual_lower
#print axioms phase_local_prefactor_limit
end PurePrefactor
end

