module
public import ESSPrescribedCutoff
public import ESSUniversalHighQuota
public import ESSUniversalPrefix
public import ESSProductCutoffLog

@[expose] public section
namespace ESS1967
open Finset BenkoskiErdos1974
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 500000

/-- No monotonicity assumption on the prescribed sequence is needed:
arbitrarily large cutoffs occur at arbitrarily late indices. -/
def UniversalCutoffUnbounded (x:ℕ→ℝ) : Prop :=
  ∀B:ℝ,∃i:ℕ,B≤x i

lemma universal_cutoff_tail_unbounded {x:ℕ→ℝ} (hu:UniversalCutoffUnbounded x)
    (N:ℕ)(B:ℝ) : ∃i≥N,B≤x i := by
  let M:=max B (1+∑i∈range N,|x i|)
  obtain ⟨i,hi⟩:=hu M
  have hB:B≤x i:=(le_max_left _ _).trans hi
  have hN : N ≤ i := by
    by_contra! hn
    have hs:|x i|≤∑j∈range N,|x j|:=
      Finset.single_le_sum (fun j _=>abs_nonneg (x j)) (Finset.mem_range.mpr hn)
    have hM:1+∑j∈range N,|x j|≤x i:=(le_max_right _ _).trans hi
    linarith only [hs,hM,le_abs_self (x i)]
  exact ⟨i,hN,hB⟩

lemma universal_loglog_tail_unbounded {x:ℕ→ℝ}
    (hu:UniversalCutoffUnbounded x)(N:ℕ)(B:ℝ) :
    ∃i≥N,B≤prescribedL (x i) := by
  obtain ⟨i,hi,hx⟩:=universal_cutoff_tail_unbounded hu N (Real.exp (Real.exp B))
  have h1:=Real.log_le_log (Real.exp_pos _) hx
  rw [Real.log_exp] at h1
  have h2:=Real.log_le_log (Real.exp_pos _) h1
  rw [Real.log_exp] at h2
  exact ⟨i,hi,h2⟩

lemma universal_prescribed_cutoff_large {x:ℕ→ℝ}
    (hx:∀i,100<x i)(hu:UniversalCutoffUnbounded x)(N:ℕ)(H:ℝ) :
    ∃i≥N,∃D:PrescribedCutoffData 100 (x i),
      H≤harmMass (primeWindow 100 D.y) := by
  obtain ⟨i,hi,hL⟩:=universal_loglog_tail_unbounded hu N
    (max (prescribedCenter 100+10) (H+prescribedCenter 100+10))
  have hlarge:prescribedCenter 100+10≤prescribedL (x i):=(le_max_left _ _).trans hL
  have hH:H+prescribedCenter 100+10≤prescribedL (x i):=(le_max_right _ _).trans hL
  obtain ⟨D⟩:=prescribed_cutoff_exists (by norm_num : 100≤(100:ℕ))
    (by linarith only [hx i]) hlarge
  refine ⟨i,hi,D,?_⟩
  linarith only [D.mass_lower,D.target_upper,hH]

structure UniversalStage (x:ℕ→ℝ) where
  idx : ℕ
  D : PrescribedCutoffData 100 (x idx)
  r : ℕ
  r_ge : 4≤r
  mass_large : (16*((r:ℝ)+3))^2≤harmMass (primeWindow 100 D.y)

abbrev UniversalStage.P {x:ℕ→ℝ}(S:UniversalStage x):Finset ℕ := primeWindow 100 S.D.y
abbrev UniversalStage.h {x:ℕ→ℝ}(S:UniversalStage x):ℝ := harmMass S.P
abbrev UniversalStage.k {x:ℕ→ℝ}(S:UniversalStage x):ℕ := universalQuota S.P S.r
abbrev UniversalStage.q {x:ℕ→ℝ}(S:UniversalStage x):ℝ := universalPoint S.P S.r
abbrev UniversalStage.tail {x:ℕ→ℝ}(S:UniversalStage x):ℝ :=
  eventProb S.P reciprocalBernoulli (fun R=>S.k≤R.card)

lemma universalStage_prime {x:ℕ→ℝ}(S:UniversalStage x) :
    ∀p∈S.P,p.Prime∧100<p := by
  intro p hp
  have h:=primeWindow_members hp
  exact ⟨h.2.2,h.1⟩

lemma universalStage_large {x:ℕ→ℝ}(S:UniversalStage x):1024≤S.h := by
  exact (universal_sqrt_large S.r_ge S.mass_large).1

lemma universalStage_hyp {x:ℕ→ℝ}(S:UniversalStage x) :
    0<S.k ∧ (S.k:ℝ)≤2*S.h ∧ universalLocalConstant S.r≤S.q ∧
      S.q≤2 ∧ S.tail≤3*S.q/(S.r:ℝ) :=
  universal_high_quota (by norm_num : 100≤(100:ℕ)) (universalStage_prime S) S.r_ge S.mass_large

lemma universalStage_q_pos {x:ℕ→ℝ}(S:UniversalStage x):0<S.q := by
  apply lt_of_lt_of_le _ (universalStage_hyp S).2.2.1
  unfold universalLocalConstant
  positivity

lemma universalStage_h_le_L {x:ℕ→ℝ}(S:UniversalStage x):
    S.h≤prescribedL (x S.idx) := by
  have hC:0≤prescribedCenter 100:=add_nonneg (essLoglogT_nonneg (by norm_num))
    (Real.log_nonneg (by norm_num))
  have h1:=S.D.mass_upper
  norm_num at h1
  have h2:=S.D.target_lower
  change harmMass (primeWindow 100 S.D.y)≤_ 
  linarith only [h1,h2,hC]

/-- Geometric coefficient bounds ensuring domination by twice the literal
old-prefix law after conditioning on an exact new total count. -/
def UniversalPrefixReady (S:Finset ℕ) (Q:Finset ℕ) (k:ℕ):Prop :=
  Q⊆S ∧ 1024≤harmMass (S\Q) ∧
  harmMass (S\Q)+(Q.card:ℝ)≤(k:ℝ) ∧
  (k:ℝ)≤(1+1/(2*((Q.card:ℝ)+1)))*(harmMass (S\Q)-3/100)

lemma universal_harm_sdiff {P Q:Finset ℕ}(hQ:Q⊆P) :
    harmMass (P\Q)=harmMass P-harmMass Q := by
  have hh:harmMass (P\Q)+harmMass Q=harmMass P:=by
    unfold harmMass
    exact Finset.sum_sdiff hQ
  linarith only [hh]

/-- Every finite history has a fresh literal prescribed stage with the
required high quota, arbitrarily large mass and exact old-prefix
coefficient domination. -/
theorem universal_stage_exists {x:ℕ→ℝ}
    (hx:∀i,100<x i)(hu:UniversalCutoffUnbounded x)
    (r N oldY oldK:ℕ)(hr:4≤r)(hy:100≤oldY) :
    ∃S:UniversalStage x,S.r=r ∧ N≤S.idx ∧ oldY<S.D.y ∧ oldK<S.k ∧
      UniversalPrefixReady S.P (primeWindow 100 oldY) S.k := by
  let Q:=primeWindow 100 oldY
  let M:ℝ:=(Q.card:ℝ)
  let hQ:=harmMass Q
  have hQ0:0≤hQ:=by dsimp [hQ,harmMass];positivity
  have hM0:0≤M:=by dsimp [M];positivity
  let e:ℝ:=1/(2*(M+1))
  have he0:0<e:=by dsimp [e];positivity
  have he1:e≤1:=by dsimp [e];exact (div_le_one (by positivity)).2 (by linarith only [hM0])
  let R:ℝ:=16*((r:ℝ)+3)+(M+1)+(oldK+1:ℝ)+hQ+1024+
    2*((r:ℝ)+1)/e+2*(1+e)*(hQ+1)/e
  have hRlarge:16*((r:ℝ)+3)≤R:=by
    dsimp [R]
    have h2:0≤2*((r:ℝ)+1)/e:=by positivity
    have h3:0≤2*(1+e)*(hQ+1)/e:=by positivity
    linarith only [h2,h3,hM0,hQ0,show 0≤(oldK:ℝ) by positivity]
  have hRM:M+1≤R:=by
    dsimp [R]
    have h1:0≤16*((r:ℝ)+3):=by positivity
    have h2:0≤2*((r:ℝ)+1)/e:=by positivity
    have h3:0≤2*(1+e)*(hQ+1)/e:=by positivity
    linarith only [h1,h2,h3,hQ0,show 0≤(oldK:ℝ) by positivity]
  have hRK:(oldK:ℝ)+1≤R:=by
    dsimp [R]
    have h1:0≤16*((r:ℝ)+3):=by positivity
    have h2:0≤2*((r:ℝ)+1)/e:=by positivity
    have h3:0≤2*(1+e)*(hQ+1)/e:=by positivity
    linarith only [h1,h2,h3,hQ0,hM0]
  have hRQ:hQ+1024≤R:=by
    dsimp [R]
    have h1:0≤16*((r:ℝ)+3):=by positivity
    have h2:0≤2*((r:ℝ)+1)/e:=by positivity
    have h3:0≤2*(1+e)*(hQ+1)/e:=by positivity
    linarith only [h1,h2,h3,hM0,show 0≤(oldK:ℝ) by positivity]
  have hR1:1≤R:=by linarith only [hRM,hM0]
  have hRr:2*((r:ℝ)+1)/e≤R:=by
    dsimp [R]
    have h1:0≤16*((r:ℝ)+3):=by positivity
    have h3:0≤2*(1+e)*(hQ+1)/e:=by positivity
    linarith only [h1,h3,hQ0,hM0,show 0≤(oldK:ℝ) by positivity]
  have hRc:2*(1+e)*(hQ+1)/e≤R:=by
    dsimp [R]
    have h1:0≤16*((r:ℝ)+3):=by positivity
    have h2:0≤2*((r:ℝ)+1)/e:=by positivity
    linarith only [h1,h2,hQ0,hM0,show 0≤(oldK:ℝ) by positivity]
  obtain ⟨idx,hidx,D,hD⟩:=universal_prescribed_cutoff_large hx hu N (R^2)
  let P:=primeWindow 100 D.y
  let h:=harmMass P
  let u:=Real.sqrt h
  have hh:R^2≤h:=hD
  have hh0:0≤h:=by nlinarith only [hh,sq_nonneg R]
  have hu0:R≤u:=(Real.le_sqrt (by linarith only [hR1]) hh0).2 hh
  have hu1:1≤u:=hR1.trans hu0
  have hu2:u^2=h:=Real.sq_sqrt hh0
  have hRh:R≤h:=by
    nlinarith only [hh,hR1,mul_nonneg (sub_nonneg.mpr hR1) (show 0≤R by linarith only [hR1])]
  have hmassLarge:(16*((r:ℝ)+3))^2≤h:=by
    exact ((sq_le_sq₀ (by positivity) (by linarith only [hR1])).2 hRlarge).trans hh
  have hY:oldY<D.y:=by
    by_contra! hnot
    have hm:=essWindow_mass_mono (T:=100) hnot
    change h≤hQ at hm
    linarith only [hRQ,hRh,hm]
  have hsub:Q⊆P:=essWindow_subset hY.le
  let k:=universalQuota P r
  have hklo:h+(r:ℝ)*u≤(k:ℝ):=(universalQuota_ceil_bounds (r:=r) hh0).1
  have hkhi:(k:ℝ)≤h+(r:ℝ)*u+1:=(universalQuota_ceil_bounds (r:=r) hh0).2.le
  have hK:oldK<k:=by
    have hr0:0≤(r:ℝ)*u:=by exact mul_nonneg (by positivity) (by linarith only [hu1])
    have hkk:(oldK:ℝ)<k:=by linarith only [hRK,hRh,hklo,hr0]
    exact_mod_cast hkk
  let S:UniversalStage x:=⟨idx,D,r,hr,hmassLarge⟩
  have hc: harmMass (P\Q)=h-hQ:=universal_harm_sdiff hsub
  refine ⟨S,rfl,hidx,hY,hK,hsub,?_,?_,?_⟩
  · change 1024≤harmMass (P\Q)
    rw [hc]
    linarith only [hRQ,hRh]
  · change harmMass (P\Q)+(Q.card:ℝ)≤(k:ℝ)
    rw [hc]
    change h-hQ+M≤(k:ℝ)
    have hrR:(4:ℝ)≤r:=by exact_mod_cast hr
    have hM:u≥M+1:=hRM.trans hu0
    have hprod:(r:ℝ)*u≥M:=by
      have hm:=mul_le_mul_of_nonneg_right hrR (show 0≤u by linarith only [hu1])
      linarith only [hm,hM,hM0,hu1]
    linarith only [hklo,hprod,hQ0]
  · change (k:ℝ)≤(1+e)*(harmMass (P\Q)-3/100)
    rw [hc]
    have hra:2*((r:ℝ)+1)≤e*u:=by
      have h:=hRr.trans hu0
      have h':2*((r:ℝ)+1)≤u*e:=(div_le_iff₀ he0).1 h
      simpa only [mul_comm] using h'
    have hrb:(r:ℝ)*u+1≤e*h/2:=by
      have hmul:=mul_le_mul_of_nonneg_right hra (show 0≤u by linarith only [hu1])
      rw [←hu2]
      nlinarith only [hmul,hu1]
    have hca:2*(1+e)*(hQ+1)≤e*h:=by
      have hbound:=hRc.trans hRh
      have h':2*(1+e)*(hQ+1)≤h*e:=(div_le_iff₀ he0).1 hbound
      simpa only [mul_comm] using h'
    have hcb:(1+e)*(hQ+3/100)≤e*h/2:=by
      have hmul:=mul_le_mul_of_nonneg_left (show hQ+3/100≤hQ+1 by norm_num)
        (show 0≤1+e by linarith only [he0])
      nlinarith only [hmul,hca]
    nlinarith only [hkhi,hrb,hcb]

end
end ESS1967
