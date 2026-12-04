module
public import PureUpper
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Topology.Order.Real

@[expose] public section
noncomputable section
namespace PurePrefactor
open scoped BigOperators Topology
open Filter Set Finset
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false

/-- Finite scalar contraction with monotone second-moment value.
Only its elementary envelope is needed, not any choice of a common
infinite optimal policy. -/
lemma recurrence_envelope (c g:ℕ→ℝ)(N:ℕ){a b:ℝ}
    (ha:0≤a)(ha1:a≤1)(hb:0≤b)
    (hc:∀k<N,c k≤c (k+1))
    (hg:∀k<N,g (k+1)≤a*g k+b*(c (k+1)-c k)):
    ∀ J L:ℕ,J+L≤N→
      g (J+L)≤a^L*g J+b*(c (J+L)-c J) := by
  have hm:∀ J L:ℕ,J+L≤N→c J≤c (J+L) := by
    intro J L
    induction L with
    | zero=>simp
    | succ L ih=>
      intro hL
      exact (ih (by omega)).trans (by
        have hh:=hc (J+L) (by omega)
        simpa [Nat.add_assoc] using hh)
  intro J L
  induction L with
  | zero=>simp
  | succ L ih=>
    intro hL
    have hp:J+L≤N:=by omega
    have hi:=ih hp
    have hnext:=hg (J+L) (by omega)
    have hmul:=mul_le_mul_of_nonneg_left hi ha
    have hdiff:0≤c (J+L)-c J:=sub_nonneg.mpr (hm J L hp)
    have hshrink:a*(b*(c (J+L)-c J))≤b*(c (J+L)-c J):=
      mul_le_of_le_one_left (mul_nonneg hb hdiff) ha1
    rw [pow_succ]
    have he:J+(L+1)=J+L+1:=by omega
    rw [he]
    nlinarith only [hnext,hmul,hshrink]

lemma pow_le_one_nat {a:ℝ}(ha:0≤a)(ha1:a≤1)(n:ℕ):a^n≤1 := by
  simpa using pow_le_pow_left₀ ha ha1 n

lemma norm_C_step {m N:ℕ}{Γ:Gram m}{p:Prior m}(P:Plan Γ N p)(hp:PositivePrior p)
    (k:ℕ)(hk:k<N){r:ℝ}(hr:0<r)(hg:unitGram Γ)
    (hov:∀i j:Fin m,i≠j→‖Γ i j‖=r):
    layer C P k/r^(2*k)≤layer C P (k+1)/r^(2*(k+1)) := by
  have h:=layer_C_step P hp k hk hr.le hg hov
  have hD:r^(2*(k+1))=r^(2*k)*r^2:=by rw [show 2*(k+1)=2*k+2 by omega,pow_add]
  calc
    _=(r^2*layer C P k)/r^(2*(k+1)):=by rw [hD];field_simp [hr.ne'] <;> ring
    _≤_:=div_le_div_of_nonneg_right h (by positivity)

lemma norm_G_step {m N:ℕ}{Γ:Gram m}{p:Prior m}(P:Plan Γ N p)(hp:PositivePrior p)
    (k:ℕ)(hk:k<N){r lam c:ℝ}(hr:0<r)(hc:0≤c)(hg:unitGram Γ)
    (hov:∀i j:Fin m,i≠j→‖Γ i j‖=r)
    (hscalar:∀u v:ℝ,0≤u→u≤1/2→0≤v→v≤1/2→v^4≤lam*u^4+c*(v-r*u)^2):
    layer G P (k+1)/r^(2*(k+1))≤(lam/r^2)*(layer G P k/r^(2*k))+
      c*(layer C P (k+1)/r^(2*(k+1))-layer C P k/r^(2*k)) := by
  have h:=layer_G_step P hp k hk hr.le hc hg hov hscalar
  calc
    _≤(lam*layer G P k+c*(layer C P (k+1)-r^2*layer C P k))/r^(2*(k+1)):=
      div_le_div_of_nonneg_right h (by positivity)
    _=_:=by
      rw [show 2*(k+1)=2*k+2 by omega,pow_add]
      field_simp [hr.ne'] <;> ring

variable {m:ℕ}[NeZero m]

/-- Infimum of the actual normalized finite harmonic cost. -/
def Cvalues (r:ℝ)(N:ℕ):Set ℝ :=
  Set.range (fun P:Plan (negativeGram m r) N (uniformPrior m)=>total C P/r^(2*N))
def bestC (r:ℝ)(N:ℕ):ℝ := sInf (Cvalues (m:=m) r N)
def supC (r:ℝ):ℝ := sSup (Set.range (bestC (m:=m) r))

lemma Cvalues_nonneg {r:ℝ}(hr:0<r)(N:ℕ){x:ℝ}(hx:x∈Cvalues (m:=m) r N):0≤x := by
  obtain ⟨P,rfl⟩:=hx
  exact div_nonneg (total_nonneg P (uniform_nonneg m) (fun q hq=>C_nonneg hq)) (by positivity)

lemma Cvalues_bddBelow {r:ℝ}(hr:0<r)(N:ℕ):BddBelow (Cvalues (m:=m) r N) :=
  ⟨0,fun _ hx=>Cvalues_nonneg hr N hx⟩

lemma Cvalues_nonempty {r:ℝ}(hm:2≤m)(hr:0<r)(hr1:r<1)(hre:r≤1/((m-1:ℕ):ℝ))
    (N:ℕ): (Cvalues (m:=m) r N).Nonempty := by
  cases N with
  | zero=>exact ⟨_,⟨Plan.done (uniformPrior m),rfl⟩⟩
  | succ N=>
    obtain ⟨K,hK,H⟩:=uniform_plan_upper hm hr hr1 hre
    obtain ⟨P,hP,hG⟩:=H N
    exact ⟨_,⟨P,rfl⟩⟩

lemma bestC_nonneg {r:ℝ}(hm:2≤m)(hr:0<r)(hr1:r<1)(hre:r≤1/((m-1:ℕ):ℝ))
    (N:ℕ):0≤bestC (m:=m) r N :=
  le_csInf (Cvalues_nonempty hm hr hr1 hre N) (fun x hx=>Cvalues_nonneg hr N hx)

lemma bestC_le {r:ℝ}(hr:0<r){N:ℕ}(P:Plan (negativeGram m r) N (uniformPrior m)):
    bestC (m:=m) r N≤total C P/r^(2*N) :=
  csInf_le (Cvalues_bddBelow hr N) ⟨P,rfl⟩

lemma bestC_prefix_le {r:ℝ}(hr:0<r){N:ℕ}(P:Plan (negativeGram m r) N (uniformPrior m))
    (k:ℕ)(hk:k≤N):
    bestC (m:=m) r k≤layer C P k/r^(2*k) := by
  obtain ⟨Q,hQ⟩:=prefix_exists P k hk
  rw [←hQ]
  exact bestC_le hr Q

lemma bestC_upper {r:ℝ}(hm:2≤m)(hr:0<r)(hr1:r<1)(hre:r≤1/((m-1:ℕ):ℝ))
    (N:ℕ):bestC (m:=m) r N≤target m := by
  cases N with
  | zero=>
    have h:=bestC_le hr (Plan.done (Γ:=negativeGram m r) (uniformPrior m))
    simp only [total,Nat.mul_zero,pow_zero,div_one,uniform_C] at h
    have hm1:1≤((m-1:ℕ):ℝ):=by exact_mod_cast (show 1≤m-1 by omega)
    unfold target
    nlinarith [mul_nonneg (sub_nonneg.mpr hm1) (show 0≤((m-1:ℕ):ℝ) by positivity)]
  | succ N=>
    obtain ⟨K,hK,H⟩:=uniform_plan_upper hm hr hr1 hre
    obtain ⟨P,hP,hG⟩:=H N
    have h:=bestC_le hr P
    rw [hP,mul_div_cancel_left₀ _ (pow_ne_zero _ hr.ne')] at h
    exact h

lemma bestC_bddAbove {r:ℝ}(hm:2≤m)(hr:0<r)(hr1:r<1)(hre:r≤1/((m-1:ℕ):ℝ)):
    BddAbove (Set.range (bestC (m:=m) r)) :=
  ⟨target m,fun x hx=>by obtain ⟨N,rfl⟩:=hx;exact bestC_upper hm hr hr1 hre N⟩

lemma bestC_le_sup {r:ℝ}(hm:2≤m)(hr:0<r)(hr1:r<1)(hre:r≤1/((m-1:ℕ):ℝ))(N:ℕ):
    bestC (m:=m) r N≤supC (m:=m) r :=
  le_csSup (bestC_bddAbove hm hr hr1 hre) ⟨N,rfl⟩

lemma supC_nonneg {r:ℝ}(hm:2≤m)(hr:0<r)(hr1:r<1)(hre:r≤1/((m-1:ℕ):ℝ)):
    0≤supC (m:=m) r :=
  (bestC_nonneg hm hr hr1 hre 0).trans (bestC_le_sup hm hr hr1 hre 0)

lemma supC_le_target {r:ℝ}(hm:2≤m)(hr:0<r)(hr1:r<1)(hre:r≤1/((m-1:ℕ):ℝ)):
    supC (m:=m) r≤target m :=
  csSup_le (range_nonempty _) (fun x hx=>by obtain ⟨N,rfl⟩:=hx;exact bestC_upper hm hr hr1 hre N)

lemma exists_prefix_near_sup {r:ℝ}{ε:ℝ}(he:0<ε):
    ∃ J:ℕ,supC (m:=m) r-ε<bestC (m:=m) r J := by
  obtain ⟨x,⟨J,rfl⟩,hx⟩:=exists_lt_of_lt_csSup (range_nonempty (bestC (m:=m) r))
    (show supC (m:=m) r-ε<supC (m:=m) r by linarith)
  exact ⟨J,hx⟩

lemma exists_plan_near_sup {r:ℝ}(hm:2≤m)(hr:0<r)(hr1:r<1)(hre:r≤1/((m-1:ℕ):ℝ))
    (N:ℕ){ε:ℝ}(he:0<ε):
    ∃ P:Plan (negativeGram m r) N (uniformPrior m),
      total C P/r^(2*N)<supC (m:=m) r+ε := by
  have h:bestC (m:=m) r N<supC (m:=m) r+ε:=by
    linarith [bestC_le_sup hm hr hr1 hre N]
  obtain ⟨x,⟨P,rfl⟩,hx⟩:=exists_lt_of_csInf_lt (Cvalues_nonempty hm hr hr1 hre N) h
  exact ⟨P,hx⟩

/-- Sharp finite-prefix harmonic obstruction: the supremum of the
actual finite adaptive values equals the full target, for all m,r.
The proof uses no claim that an infinite optimum is attained. -/
theorem pure_negative_supC {r:ℝ}(hm:2≤m)(hr:0<r)(hr1:r<1)(hre:r≤1/((m-1:ℕ):ℝ)):
    supC (m:=m) r=target m := by
  apply le_antisymm (supC_le_target hm hr hr1 hre)
  by_contra hnot
  let F:=supC (m:=m) r
  let Q:=target m
  have hF:0≤F:=supC_nonneg hm hr hr1 hre
  have hFQ:F<Q:=lt_of_not_ge hnot
  let δ:ℝ:=(Q-F)/(8*(m:ℝ)*(F+1))
  have hmR:0<(m:ℝ):=by exact_mod_cast (show 0<m by omega)
  have hd:0<δ:=by dsimp [δ];positivity
  let A:ℝ:=1+4*δ*(m:ℝ)
  let D:ℝ:=4+2*δ⁻¹^3
  have hA:0<A:=by dsimp [A];positivity
  have hD:0<D:=by dsimp [D];positivity
  have hgap:0<Q-A*F:=by
    have hEq:4*δ*(m:ℝ)*(F+1)=(Q-F)/2:=by
      dsimp [δ]
      field_simp <;> ring
    have hd2:0<4*δ*(m:ℝ):=by positivity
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
  obtain ⟨J,hJ⟩:=exists_prefix_near_sup (m:=m) (r:=r) he
  let K:ℝ:=G (uniformPrior m)+b*(Q+1)
  have hK:0≤K:=by dsimp [K,Q,target];positivity [G_nonneg (uniform_nonneg m),hb]
  have htend:Tendsto (fun L:ℕ=>a^L*K) atTop (𝓝 0):=by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ha ha1).mul_const K
  obtain ⟨L,hL⟩:=Metric.tendsto_atTop.mp htend ε he
  let L':ℕ:=max L 1
  let N:ℕ:=J+L'
  have hN:0<N:=by dsimp [N,L'];omega
  obtain ⟨P,hP⟩:=exists_plan_near_sup hm hr hr1 hre N he
  let c(k:ℕ):ℝ:=layer C P k/r^(2*k)
  let g(k:ℕ):ℝ:=layer G P k/r^(2*k)
  have hc(k:ℕ)(hk:k<N):c k≤c (k+1):=
    norm_C_step P (uniform_nonneg m) k hk hr (negativeGram_unit m r)
      (fun i j hij=>negativeGram_norm hr.le hij)
  have hg(k:ℕ)(hk:k<N):g (k+1)≤a*g k+b*(c (k+1)-c k):=
    norm_G_step P (uniform_nonneg m) k hk hr hb (negativeGram_unit m r)
      (fun i j hij=>negativeGram_norm hr.le hij) hscalar
  have hcN:c N<F+ε:=by simpa [c,layer_terminal,F] using hP
  have hcJ:F-ε<c J:=hJ.trans_le (bestC_prefix_le hr P J (by dsimp [N];omega))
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
    have h:=recurrence_envelope c g N ha ha1.le hb hc hg 0 J (by dsimp [N];omega)
    simp only [zero_add] at h
    rw [hg0] at h
    have hPow:=mul_le_of_le_one_left (G_nonneg (uniform_nonneg m)) (pow_le_one_nat ha ha1.le J)
    have hcJ' :c J-c 0≤Q+1:=by
      have hFQ':F≤Q:=supC_le_target hm hr hr1 hre
      linarith
    have hmul:=mul_le_mul_of_nonneg_left hcJ' hb
    dsimp [K]
    linarith
  have hdecay:a^L'*K<ε:=by
    have hh:=hL L' (le_max_left _ _)
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg (pow_nonneg ha _) hK)] at hh
    exact hh
  have hgN:g N≤(1+2*b)*ε:=by
    have h:=recurrence_envelope c g N ha ha1.le hb hc hg J L' (by rfl)
    change g N≤a^L'*g J+b*(c N-c J) at h
    have hm1:=mul_le_mul_of_nonneg_left hgJ (pow_nonneg ha L')
    have hm2:=mul_le_mul_of_nonneg_left (show c N-c J≤2*ε by linarith) hb
    nlinarith only [h,hm1,hm2,hdecay]
  have hT:=uniform_plan_T_lower P hN hr.le
  have hTerm:=plan_T_terminal_bound P (uniform_nonneg m) hd
  have hscaled:Q≤A*c N+D*g N:=by
    dsimp [Q,A,D,c,g]
    simp only [layer_terminal]
    have hh:=hT.trans hTerm
    have hD0:0<r^(2*N):=pow_pos hr _
    have hdiv:target m≤((1+4*δ*(m:ℝ))*total C P+(4+2*δ⁻¹^3)*total G P)/r^(2*N) :=
      (le_div_iff₀ hD0).mpr (by simpa [mul_comm] using hh)
    convert hdiv using 1 <;> ring
  have hcA:=mul_le_mul_of_nonneg_left hcN.le hA.le
  have hgD:=mul_le_mul_of_nonneg_left hgN hD.le
  nlinarith only [hscaled,hcA,hgD,hegap,hgap]

/-- A finite prefix certifies any prescribed accuracy below the sharp
harmonic prefactor for every subsequent full measurement plan. -/
theorem finite_prefix_target {r:ℝ}(hm:2≤m)(hr:0<r)(hr1:r<1)(hre:r≤1/((m-1:ℕ):ℝ))
    {ε:ℝ}(he:0<ε):
    ∃ J:ℕ,∀ P:Plan (negativeGram m r) J (uniformPrior m),
      target m-ε<total C P/r^(2*J) := by
  obtain ⟨J,hJ⟩:=exists_prefix_near_sup (m:=m) (r:=r) he
  rw [pure_negative_supC hm hr hr1 hre] at hJ
  exact ⟨J,fun P=>hJ.trans_le (bestC_le hr P)⟩

#print axioms recurrence_envelope
#print axioms pure_negative_supC
#print axioms finite_prefix_target
end PurePrefactor
end

