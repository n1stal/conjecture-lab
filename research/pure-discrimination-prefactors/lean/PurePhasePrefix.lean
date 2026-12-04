module
public import PurePhaseTransport

@[expose] public section
noncomputable section
namespace PurePrefactor
open scoped BigOperators Topology
open Filter Set Finset
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 7000000
set_option maxRecDepth 4096

variable {m:ℕ}[NeZero m]{Γ:Gram m}

/-- All horizons genuinely exist for an actual pure ensemble, e.g.
the complete identity one-outcome measurement on every copy. -/
def phaseDummyPlan {d:ℕ}(ψ:Fin m→Hilbert d):
    (N:ℕ)→(p:Prior m)→Plan (actualGram ψ) N p
  | 0,p=>.done p
  | n+1,p=>
    let M:=weightedOfPOVM (dummyPOVM d) ψ p
    .branch M (fun y=>phaseDummyPlan ψ n (posterior M y))

def phaseCvalues (Γ:Gram m)(r:ℝ)(N:ℕ):Set ℝ :=
  Set.range (fun P:Plan Γ N (uniformPrior m)=>total C P/r^(2*N))
def phaseBestC (Γ:Gram m)(r:ℝ)(N:ℕ):ℝ:=sInf (phaseCvalues Γ r N)
def phaseSupC (Γ:Gram m)(r:ℝ):ℝ:=sSup (Set.range (phaseBestC Γ r))

lemma phaseCvalues_nonneg {r:ℝ}(hr:0<r)(N:ℕ){x:ℝ}(hx:x∈phaseCvalues Γ r N):0≤x := by
  obtain ⟨P,rfl⟩:=hx
  exact div_nonneg (total_nonneg P (uniform_nonneg m) (fun q hq=>C_nonneg hq)) (by positivity)

lemma phaseCvalues_bddBelow {r:ℝ}(hr:0<r)(N:ℕ):BddBelow (phaseCvalues Γ r N) :=
  ⟨0,fun _ hx=>phaseCvalues_nonneg hr N hx⟩

lemma phaseCvalues_nonempty
    (hNon:∀N:ℕ,Nonempty (Plan Γ N (uniformPrior m)))(r:ℝ)(N:ℕ):
    (phaseCvalues Γ r N).Nonempty := by
  obtain ⟨P⟩:=hNon N
  exact ⟨_,⟨P,rfl⟩⟩

lemma phaseBestC_nonneg {r:ℝ}(hr:0<r)
    (hNon:∀N:ℕ,Nonempty (Plan Γ N (uniformPrior m)))(N:ℕ):0≤phaseBestC Γ r N :=
  le_csInf (phaseCvalues_nonempty hNon r N) (fun x hx=>phaseCvalues_nonneg hr N hx)

lemma phaseBestC_le {r:ℝ}(hr:0<r){N:ℕ}(P:Plan Γ N (uniformPrior m)):
    phaseBestC Γ r N≤total C P/r^(2*N) :=
  csInf_le (phaseCvalues_bddBelow hr N) ⟨P,rfl⟩

lemma phaseBestC_prefix_le {r:ℝ}(hr:0<r){N:ℕ}(P:Plan Γ N (uniformPrior m))
    (k:ℕ)(hk:k≤N):
    phaseBestC Γ r k≤layer C P k/r^(2*k) := by
  obtain ⟨Q,hQ⟩:=prefix_exists P k hk
  rw [←hQ]
  exact phaseBestC_le hr Q

lemma phaseBestC_le_sup {r:ℝ}(hB:BddAbove (Set.range (phaseBestC Γ r)))(N:ℕ):
    phaseBestC Γ r N≤phaseSupC Γ r :=
  le_csSup hB ⟨N,rfl⟩

lemma phaseSupC_nonneg {r:ℝ}(hr:0<r)
    (hNon:∀N:ℕ,Nonempty (Plan Γ N (uniformPrior m)))
    (hB:BddAbove (Set.range (phaseBestC Γ r))):0≤phaseSupC Γ r :=
  (phaseBestC_nonneg hr hNon 0).trans (phaseBestC_le_sup hB 0)

lemma phase_exists_prefix_near_sup {r:ℝ}{ε:ℝ}(he:0<ε):
    ∃ J:ℕ,phaseSupC Γ r-ε<phaseBestC Γ r J := by
  obtain ⟨x,⟨J,rfl⟩,hx⟩:=exists_lt_of_lt_csSup (range_nonempty (phaseBestC Γ r))
    (show phaseSupC Γ r-ε<phaseSupC Γ r by linarith)
  exact ⟨J,hx⟩

lemma phase_exists_plan_near_sup {r:ℝ}(hr:0<r)
    (hNon:∀N:ℕ,Nonempty (Plan Γ N (uniformPrior m)))
    (hB:BddAbove (Set.range (phaseBestC Γ r)))(N:ℕ){ε:ℝ}(he:0<ε):
    ∃ P:Plan Γ N (uniformPrior m),total C P/r^(2*N)<phaseSupC Γ r+ε := by
  have h:phaseBestC Γ r N<phaseSupC Γ r+ε:=by
    linarith [phaseBestC_le_sup hB N]
  obtain ⟨x,⟨P,rfl⟩,hx⟩:=exists_lt_of_csInf_lt (phaseCvalues_nonempty hNon r N) h
  exact ⟨P,hx⟩

/-- Any bounded sequence of actual finite-prefix harmonic optimum
values has supremum at least the phase-free uniform target. -/

theorem phase_supC_lower {r:ℝ}(hm:2≤m)(hr:0<r)(hr1:r<1)
    (hg:unitGram Γ)(hov:∀i j:Fin m,i≠j→‖Γ i j‖=r)
    (hNon:∀N:ℕ,Nonempty (Plan Γ N (uniformPrior m)))
    (hB:BddAbove (Set.range (phaseBestC Γ r))):
    target m≤phaseSupC Γ r := by
  by_contra hnot
  let F:=phaseSupC Γ r
  let Q:=target m
  have hF:0≤F:=phaseSupC_nonneg hr hNon hB
  have hFQ:F<Q:=lt_of_not_ge hnot
  let δ:ℝ:=(Q-F)/(8*(m:ℝ)*(1+(m:ℝ)^2)*(F+1))
  have hmR:0<(m:ℝ):=by exact_mod_cast (show 0<m by omega)
  have hd:0<δ:=by dsimp [δ];positivity
  let A:ℝ:=1+4*δ*(m:ℝ)*(1+(m:ℝ)^2)
  let D:ℝ:=4+2*δ⁻¹^3*(1+(m:ℝ)^2)
  have hA:0<A:=by dsimp [A];positivity
  have hD:0<D:=by dsimp [D];positivity
  have hgap:0<Q-A*F:=by
    have hEq:4*δ*(m:ℝ)*(1+(m:ℝ)^2)*(F+1)=(Q-F)/2:=by
      dsimp [δ]
      field_simp <;> ring
    have hd2:0<4*δ*(m:ℝ)*(1+(m:ℝ)^2):=by positivity
    dsimp [A]
    nlinarith only [hEq,hd2,hFQ]
  obtain ⟨lam,b,hlam,hlam1,hb,hscalar⟩:=fourth_scalar_constants hr hr1
  let a:=lam/r^2
  have ha:0≤a:=div_nonneg hlam (sq_nonneg r)
  have ha1:a<1:=(div_lt_one (sq_pos_of_pos hr)).mpr hlam1
  let ε:ℝ:=min 1 ((Q-A*F)/(2*(A+D*(1+2*b))))
  have he:0<ε:=by
    have hden:0<2*(A+D*(1+2*b)):=by positivity
    exact lt_min (by norm_num) (div_pos hgap hden)
  have he1:ε≤1:=min_le_left _ _
  have hegap:(A+D*(1+2*b))*ε≤(Q-A*F)/2:=by
    have hden:0<A+D*(1+2*b):=by positivity
    have hh:=mul_le_mul_of_nonneg_left (min_le_right 1 ((Q-A*F)/(2*(A+D*(1+2*b))))) hden.le
    change (A+D*(1+2*b))*ε≤(A+D*(1+2*b))*((Q-A*F)/(2*(A+D*(1+2*b)))) at hh
    have hx:(A+D*(1+2*b))*((Q-A*F)/(2*(A+D*(1+2*b))))=(Q-A*F)/2:=by
      field_simp <;> ring
    rw [hx] at hh
    exact hh
  obtain ⟨J,hJ⟩:=phase_exists_prefix_near_sup (Γ:=Γ) (r:=r) he
  let K:ℝ:=G (uniformPrior m)+b*(Q+1)
  have hK:0≤K:=by dsimp [K,Q,target];positivity [G_nonneg (uniform_nonneg m),hb]
  have htend:Tendsto (fun L:ℕ=>a^L*K) atTop (𝓝 0):=by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ha ha1).mul_const K
  obtain ⟨L,hL⟩:=Metric.tendsto_atTop.mp htend ε he
  let L':ℕ:=max L 1
  let N:ℕ:=J+L'
  have hN:0<N:=by dsimp [N,L'];omega
  obtain ⟨P,hP⟩:=phase_exists_plan_near_sup hr hNon hB N he
  let c(k:ℕ):ℝ:=layer C P k/r^(2*k)
  let g(k:ℕ):ℝ:=layer G P k/r^(2*k)
  have hc(k:ℕ)(hk:k<N):c k≤c (k+1):=
    norm_C_step P (uniform_nonneg m) k hk hr hg hov
  have hgstep(k:ℕ)(hk:k<N):g (k+1)≤a*g k+b*(c (k+1)-c k):=
    norm_G_step P (uniform_nonneg m) k hk hr hb hg hov hscalar
  have hcN:c N<F+ε:=by simpa [c,layer_terminal,F] using hP
  have hcJ:F-ε<c J:=hJ.trans_le (phaseBestC_prefix_le hr P J (by dsimp [N];omega))
  have hc0:0≤c 0:=by simpa [c] using C_nonneg (uniform_nonneg m)
  have hg0:g 0=G (uniformPrior m):=by simp [g,layer_zero]
  have hcmono:∀k l:ℕ,k≤l→l≤N→c k≤c l := by
    intro k l
    induction l with
    | zero=>
      intro hk _
      have he':k=0:=by omega
      subst k
      exact le_rfl
    | succ l ih=>
      intro hk hl
      by_cases hl':k=l+1
      · subst k;exact le_rfl
      · exact (ih (by omega) (by omega)).trans (hc l (by omega))
  have hJle:c J≤c N:=hcmono J N (by dsimp [N];omega) le_rfl
  have hgJ:g J≤K:=by
    have h:=recurrence_envelope c g N ha ha1.le hb hc hgstep 0 J (by dsimp [N];omega)
    simp only [zero_add] at h
    rw [hg0] at h
    have hPow:=mul_le_of_le_one_left (G_nonneg (uniform_nonneg m)) (pow_le_one_nat ha ha1.le J)
    have hcJ' :c J-c 0≤Q+1:=by
      have hFQ':F≤Q:=hFQ.le
      linarith
    have hmul:=mul_le_mul_of_nonneg_left hcJ' hb
    dsimp [K]
    linarith
  have hdecay:a^L'*K<ε:=by
    have hh:=hL L' (le_max_left _ _)
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg (pow_nonneg ha _) hK)] at hh
    exact hh
  have hgN:g N≤(1+2*b)*ε:=by
    have h:=recurrence_envelope c g N ha ha1.le hb hc hgstep J L' (by rfl)
    change g N≤a^L'*g J+b*(c N-c J) at h
    have hm1:=mul_le_mul_of_nonneg_left hgJ (pow_nonneg ha L')
    have hm2:=mul_le_mul_of_nonneg_left (show c N-c J≤2*ε by linarith) hb
    nlinarith only [h,hm1,hm2,hdecay]
  have hT:=plan_U_lower P (uniform_nonneg m) hg hr.le hov
  rw [uniform_U] at hT
  have hTerm:=plan_U_terminal_bound P (uniform_nonneg m) hd
  have hscaled:Q≤A*c N+D*g N:=by
    dsimp [Q,A,D,c,g]
    simp only [layer_terminal]
    have hh:=hT.trans hTerm
    have hD0:0<r^(2*N):=pow_pos hr _
    have hdiv:target m≤((1+4*δ*(m:ℝ)*(1+(m:ℝ)^2))*total C P+(4+2*δ⁻¹^3*(1+(m:ℝ)^2))*total G P)/r^(2*N) :=
      (le_div_iff₀ hD0).mpr (by simpa [mul_comm] using hh)
    convert hdiv using 1 <;> ring
  have hcA:=mul_le_mul_of_nonneg_left hcN.le hA.le
  have hgD:=mul_le_mul_of_nonneg_left hgN hD.le
  nlinarith only [hscaled,hcA,hgD,hegap,hgap]


/-- A finite prefix certifies the universal lower factor for any
phase and any equi-overlap magnitude r strictly between zero and one.
No small-overlap bound is needed for this direction. -/
theorem phase_finite_prefix_target {r:ℝ}(hm:2≤m)(hr:0<r)(hr1:r<1)
    (hg:unitGram Γ)(hov:∀i j:Fin m,i≠j→‖Γ i j‖=r)
    (hNon:∀N:ℕ,Nonempty (Plan Γ N (uniformPrior m)))
    {ε:ℝ}(he:0<ε):
    ∃ J:ℕ,∀ P:Plan Γ J (uniformPrior m),target m-ε<total C P/r^(2*J) := by
  by_contra hn
  have hUpper(N:ℕ):phaseBestC Γ r N≤target m-ε:=by
    by_contra h
    apply hn
    exact ⟨N,fun P=>(lt_of_not_ge h).trans_le (phaseBestC_le hr P)⟩
  have hB:BddAbove (Set.range (phaseBestC Γ r)):=by
    refine ⟨target m-ε,?_⟩
    rintro x ⟨N,rfl⟩
    exact hUpper N
  have hsup:phaseSupC Γ r≤target m-ε:=
    csSup_le (range_nonempty _) (by rintro x ⟨N,rfl⟩;exact hUpper N)
  have hlo:=phase_supC_lower hm hr hr1 hg hov hNon hB
  linarith

#print axioms phase_supC_lower
#print axioms phase_finite_prefix_target
end PurePrefactor
end

