module
public import PureDecision

@[expose] public section
noncomputable section
namespace PurePrefactor
open scoped BigOperators Topology
open Filter Set
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

variable {m:ℕ}[NeZero m]

lemma denominator_ge_one (m:ℕ){ρ:ℝ}(hρ:0≤ρ):1≤denominator m ρ:=by
  unfold denominator
  linarith [show 0≤(m:ℝ)*((m-1:ℕ):ℝ)*ρ/4 by positivity]
lemma denominator_tendsto {r:ℝ}(hr:0≤r)(hr1:r<1)(m:ℕ):
    Tendsto (fun n:ℕ=>denominator m (r^n)) atTop (𝓝 1) := by
  unfold denominator
  have h:=tendsto_pow_atTop_nhds_zero_of_lt_one hr hr1
  simpa using (tendsto_const_nhds (x:=(1:ℝ))).add
    ((h.const_mul ((m:ℝ)*((m-1:ℕ):ℝ))).div_const 4)

/-- Universal asymptotic lower for all actual horizon-dependent
adaptive measurement policies. -/
theorem local_prefactor_uniform_lower {r:ℝ}(hm:2≤m)(hr:0<r)(hr1:r<1)
    (hre:r≤1/((m-1:ℕ):ℝ)) {ε:ℝ}(he:0<ε):
    ∃ N0:ℕ,∀ N≥N0,∀ P:Plan (negativeGram m r) N (uniformPrior m),
      target m-ε<total mapError P/r^(2*N) := by
  let Q:=target m
  have hQ:0≤Q:=by unfold Q target;positivity
  obtain ⟨J,hJ⟩:=finite_prefix_target hm hr hr1 hre (show 0<ε/2 by positivity)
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
  have hBound:=actual_prefix_error_lower P (uniform_nonneg m) (negativeGram_unit m r) hr.le
    (fun i j hij=>negativeGram_norm hr.le hij) J hJN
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
theorem local_prefactor_uniform_upper {r:ℝ}(hm:2≤m)(hr:0<r)(hr1:r<1)
    (hre:r≤1/((m-1:ℕ):ℝ)) {ε:ℝ}(he:0<ε):
    ∃ N0:ℕ,∀ N≥N0,∃ P:Plan (negativeGram m r) N (uniformPrior m),
      total mapError P/r^(2*N)<target m+ε := by
  obtain ⟨K,hK,H⟩:=uniform_plan_upper hm hr hr1 hre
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

def localErrorValues (r:ℝ)(N:ℕ):Set ℝ :=
  Set.range (fun P:Plan (negativeGram m r) N (uniformPrior m)=>total mapError P/r^(2*N))
def localNormalized (r:ℝ)(N:ℕ):ℝ:=sInf (localErrorValues (m:=m) r N)

lemma localErrorValues_nonempty {r:ℝ}(hm:2≤m)(hr:0<r)(hr1:r<1)
    (hre:r≤1/((m-1:ℕ):ℝ))(N:ℕ):(localErrorValues (m:=m) r N).Nonempty := by
  obtain ⟨_,⟨P,rfl⟩⟩:=Cvalues_nonempty hm hr hr1 hre N
  exact ⟨_,⟨P,rfl⟩⟩
lemma localErrorValues_bddBelow {r:ℝ}(hr:0<r)(N:ℕ):BddBelow (localErrorValues (m:=m) r N) :=
  ⟨0,fun x hx=>by
    obtain ⟨P,rfl⟩:=hx
    exact div_nonneg (total_nonneg P (uniform_nonneg m) (fun q hq=>mapError_nonneg hq)) (by positivity)⟩

/-- Exact asymptotic normalized optimal individual-copy error. -/
theorem local_prefactor_limit {r:ℝ}(hm:2≤m)(hr:0<r)(hr1:r<1)(hre:r≤1/((m-1:ℕ):ℝ)):
    Tendsto (localNormalized (m:=m) r) atTop (𝓝 (target m)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε he
  obtain ⟨J,hJ⟩:=local_prefactor_uniform_lower hm hr hr1 hre (show 0<ε/2 by positivity)
  obtain ⟨K,hK⟩:=local_prefactor_uniform_upper hm hr hr1 hre (show 0<ε/2 by positivity)
  refine ⟨max J K,?_⟩
  intro N hN
  have hlow:target m-ε/2≤localNormalized (m:=m) r N:=by
    apply le_csInf (localErrorValues_nonempty hm hr hr1 hre N)
    intro x hx
    obtain ⟨P,rfl⟩:=hx
    exact (hJ N (le_trans (le_max_left _ _) hN) P).le
  obtain ⟨P,hP⟩:=hK N (le_trans (le_max_right _ _) hN)
  have hup:localNormalized (m:=m) r N<target m+ε/2:=
    (csInf_le (localErrorValues_bddBelow hr N) ⟨P,rfl⟩).trans_lt hP
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

#print axioms local_prefactor_uniform_lower
#print axioms local_prefactor_uniform_upper
#print axioms local_prefactor_limit
end PurePrefactor
end

