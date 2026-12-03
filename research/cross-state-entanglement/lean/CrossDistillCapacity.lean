module
public import CrossDistillAchieve
import Mathlib.Tactic.FieldSimp
@[expose] public section
open Matrix Finset Complex Filter
open scoped BigOperators ComplexConjugate ComplexOrder MatrixOrder Topology
namespace PlatypusPPT
namespace General
namespace Cross
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option maxRecDepth 4000
set_option maxHeartbeats 2400000
variable {m:ℕ}

theorem state_rate_achievable (w:Weights m) (hw:w.entangled)
    (c:Root w) {R:ℝ} (hR:R≤c.rate):DistillAchievable w R:=by
  intro ε hε
  let η:=min (ε/4) (c.rate/4)
  have hη:0<η:=lt_min (by linarith) (by linarith[c.rate_pos hw])
  have hgap:0<c.rate-η:=by have h:=min_le_right (ε/4) (c.rate/4);unfold η;linarith[c.rate_pos hw]
  have hdiff:0<c.rate-η-(R-ε):=by have h:=min_le_left (ε/4) (c.rate/4);unfold η;linarith
  obtain ⟨δ,hδ,N1,hN1⟩:=state_fidelity_lower w hw c hη
  obtain ⟨N2,hN2⟩:=eventually_atTop.mp ((exp_error_limit m hδ).eventually_lt_const hε)
  obtain ⟨N3,hN3⟩:=exists_nat_gt (Real.log 3/(c.rate-η))
  obtain ⟨N4,hN4⟩:=exists_nat_gt (Real.log 2/(c.rate-η-(R-ε)))
  refine ⟨max (max N1 N2) (max N3 N4),?_⟩
  intro N hN
  have h1:N1≤N:=le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have h2:N2≤N:=le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have h3:N3≤N:=le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have h4:N4≤N:=le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  let x:=Real.exp ((N:ℝ)*(c.rate-η))
  let K:=⌊x⌋₊
  have hx:0<x:=Real.exp_pos _
  have h3R:(N3:ℝ)≤N:=by exact_mod_cast h3
  have h4R:(N4:ℝ)≤N:=by exact_mod_cast h4
  have hX3:3<x:=by
    unfold x
    rw[←Real.exp_log (by norm_num : (0:ℝ)<3)]
    apply Real.exp_lt_exp.mpr
    exact (div_lt_iff₀ hgap).1 (hN3.trans_le h3R)
  have hk1:1<K:=by
    have he:3≤K:=Nat.le_floor (by exact hX3.le)
    omega
  have hk:0<K:=by omega
  have hKx:(K:ℝ)≤x:=Nat.floor_le hx.le
  have hKhalf:x/2≤(K:ℝ):=by
    have he:=Nat.lt_floor_add_one x
    change x<(K:ℝ)+1 at he
    linarith
  have hGap:Real.log 2<(N:ℝ)*(c.rate-η-(R-ε)):=(div_lt_iff₀ hdiff).1 (hN4.trans_le h4R)
  have hRate:Real.exp ((N:ℝ)*(R-ε))≤x/2:=by
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).2
    unfold x
    rw[←Real.exp_log (by norm_num : (0:ℝ)<2),←Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  obtain ⟨L,hL,hP⟩:=hN1 N h1 K hk1 hKx
  refine ⟨K,hk,hRate.trans hKhalf,L,hL,?_⟩
  have hE:=hN2 N h2
  linarith

theorem state_rate_excludes (w:Weights m) (hw:w.entangled)
    (c:Root w) {R:ℝ} (hR:c.rate<R):¬DistillAchievable w R:=by
  intro h
  let ε:=min ((R-c.rate)/3) (1/4)
  have hε:0<ε:=lt_min (by linarith) (by norm_num)
  have hε1:ε≤1/4:=min_le_right _ _
  have hε2:ε≤(R-c.rate)/3:=min_le_left _ _
  obtain ⟨N1,hN1⟩:=h ε hε
  obtain ⟨N2,hN2⟩:=eventually_atTop.mp ((stateConverseTail_limit c hε).eventually_lt_const (by norm_num : (0:ℝ)<1/2))
  let N:=max N1 N2
  obtain ⟨K,hK,hRate,L,hL,hP⟩:=hN1 N (le_max_left _ _)
  have hRate':Real.exp ((N:ℝ)*(c.rate+ε))≤(K:ℝ):=by
    apply le_trans _ hRate
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg N)
  have hupper:=state_fidelity_upper c hw L hL hK hε hRate'
  change distillFidelity w L≤stateConverseTail c ε N at hupper
  have htail:=hN2 N (le_max_right _ _)
  linarith


theorem state_rate_zero_achievable (w:Weights m){R:ℝ}(hR:R≤0):
    DistillAchievable w R:=by
  intro ε hε
  refine ⟨0,?_⟩
  intro N _
  have h:Real.exp ((N:ℝ)*(R-ε))≤1:=by
    rw[←Real.exp_zero]
    apply Real.exp_le_exp.mpr
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg N) (by linarith)
  refine ⟨1,by omega,by simpa using h,eraseOne,eraseOne_PT,?_⟩
  unfold distillFidelity
  rw[eraseOne_fidelity (wordTensor_density (state_density w) N)]
  linarith

theorem state_zero_tail_limit {η:ℝ}(hη:0<η):
    Tendsto (fun N:ℕ=>Real.exp (-η*(N:ℝ))) atTop (𝓝 0):=by
  simpa using (polynomial_exp_limit 0 hη)

theorem state_zero_rate_excludes (w:Weights m)(hw:¬w.entangled){R:ℝ}(hR:0<R):
    ¬DistillAchievable w R:=by
  intro h
  let ε:=min (R/3) (1/4)
  have hε:0<ε:=lt_min (by linarith) (by norm_num)
  obtain ⟨N1,hN1⟩:=h ε hε
  obtain ⟨N2,hN2⟩:=eventually_atTop.mp ((state_zero_tail_limit hε).eventually_lt_const (by norm_num : (0:ℝ)<1/2))
  let N:=max N1 N2
  obtain ⟨K,hK,hRate,L,hL,hP⟩:=hN1 N (le_max_left _ _)
  have hε1:ε≤1/4:=min_le_right _ _
  have hε2:ε≤R/3:=min_le_left _ _
  have hRate':Real.exp ((N:ℝ)*ε)≤(K:ℝ):=le_trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg N))) hRate
  have hupper:=state_fidelity_upper_separable w hw L hL hK
  have hbound:1/(K:ℝ)≤Real.exp (-ε*(N:ℝ)):=by
    have h:=one_div_le_one_div_of_le (Real.exp_pos ((N:ℝ)*ε)) hRate'
    simp only[one_div] at h
    rw[←Real.exp_neg] at h
    simpa[neg_mul,mul_comm] using h
  linarith[hN2 N (le_max_right _ _)]

/-- Exact physical PPT distillable entanglement in nats, including
zero support and all zero-orientation branches. -/
def distillRate (w:Weights m):ℝ:=by
  classical
  exact if h:w.entangled then (Classical.choice (root_exists w h)).rate else 0

theorem distillRate_root {w:Weights m}(h:w.entangled)(c:Root w):
    distillRate w=c.rate:=by
  classical
  unfold distillRate
  simp only[h, dite_true]
  let d:Root w:=Classical.choice (root_exists w h)
  have hs:=root_unique_coordinates d c
  change d.rate=c.rate
  unfold Root.rate Root.localRate Root.logA Root.logB Root.A Root.B
  rw[hs]

theorem distillRate_zero {w:Weights m}(h:¬w.entangled):distillRate w=0:=by
  classical
  simp[distillRate,h]

theorem cross_distillable_exact (w:Weights m)(R:ℝ):
    DistillAchievable w R↔R≤distillRate w:=by
  by_cases hw:w.entangled
  · let c:=Classical.choice (root_exists w hw)
    rw[distillRate_root hw c]
    refine ⟨?_,state_rate_achievable w hw c⟩
    intro h
    by_contra! hR
    exact state_rate_excludes w hw c hR h
  · rw[distillRate_zero hw]
    refine ⟨?_,state_rate_zero_achievable w⟩
    intro h
    by_contra! hR
    exact state_zero_rate_excludes w hw hR h

/-- Uniform strong converse over every actual PPT-preserving CPTP
distillation map, not only the type-conditioned attaining maps. -/
theorem cross_distillable_strong_converse (w:Weights m){η ε:ℝ}(hη:0<η)(hε:0<ε):
    ∃N0:ℕ,∀N≥N0,∀K:ℕ,0<K→
      Real.exp ((N:ℝ)*(distillRate w+η))≤(K:ℝ)→
      ∀L:DistillMap m N K,PPTMap L→distillFidelity w L≤ε:=by
  by_cases hw:w.entangled
  · let c:=Classical.choice (root_exists w hw)
    obtain ⟨N0,hN0⟩:=eventually_atTop.mp ((stateConverseTail_limit c hη).eventually_lt_const hε)
    refine ⟨N0,?_⟩
    intro N hN K hK hRate L hL
    rw[distillRate_root hw c] at hRate
    have hu:=state_fidelity_upper c hw L hL hK hη hRate
    change distillFidelity w L≤stateConverseTail c η N at hu
    exact hu.trans (hN0 N hN).le
  · obtain ⟨N0,hN0⟩:=eventually_atTop.mp ((state_zero_tail_limit hη).eventually_lt_const hε)
    refine ⟨N0,?_⟩
    intro N hN K hK hRate L hL
    rw[distillRate_zero hw,zero_add] at hRate
    have hu:=state_fidelity_upper_separable w hw L hL hK
    have hbound:1/(K:ℝ)≤Real.exp (-η*(N:ℝ)):=by
      have h:=one_div_le_one_div_of_le (Real.exp_pos ((N:ℝ)*η)) hRate
      simp only[one_div] at h
      rw[←Real.exp_neg] at h
      simpa[neg_mul,mul_comm] using h
    exact hu.trans (hbound.trans (hN0 N hN).le)

#print axioms cross_distillable_exact
#print axioms cross_distillable_strong_converse
#print axioms distillRate_root
end
end Cross
end General
end PlatypusPPT
