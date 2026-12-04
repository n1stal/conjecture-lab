module
public import BaxterTruncCircle
public import NLFTWienerHalf
public import NLFTGeometric

@[expose] public section
noncomputable section
namespace BaxterNLFT
open scoped BigOperators Topology
open Filter Set
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false

/-- The exact finite spectral-factor equation for a=1+g on the
native anti-analytic band, not an assumed factorization theorem. -/
def fixedStep (s:Mode) (X g:Laurent) : Laurent :=
  halfNeg (signL s*X-g*reflect g)
def fixedRadius (C u:ℝ) : ℝ := 2*C*u

theorem fixedRadius_bounds (C u:ℝ) (hC:1≤C) (hu:0≤u) (hsmall:8*C^2*u≤1) :
    0≤fixedRadius C u ∧ fixedRadius C u<1 := by
  have hC0:0≤C:=by linarith
  have hm:=mul_le_mul_of_nonneg_right hC (mul_nonneg hC0 hu)
  unfold fixedRadius
  exact ⟨by positivity,by nlinarith⟩

theorem fixedStep_stays (s:Mode) (X:Laurent) (D:ℕ) (C u:ℝ)
    (hX:Band D X) (hXC:CircleBound X u) (hC:1≤C)
    (hsmall:8*C^2*u≤1) (hL:HalfCircleBound D C)
    (g:Laurent) (hg:AntiBand D g) (hgC:CircleBound g (fixedRadius C u)) :
    AntiBand D (fixedStep s X g) ∧ CircleBound (fixedStep s X g) (fixedRadius C u) := by
  have hu:=circle_nonneg hXC
  have hC0:0≤C:=by linarith
  let r:=fixedRadius C u
  have hY:Band D (signL s*X-g*reflect g):=
    band_sub (support_sign_mul hX s) (antiBand_reflect_mul hg hg)
  have hYc:CircleBound (signL s*X-g*reflect g) (u+r*r):=
    circle_sub (signL_circle_mul s hXC) (circle_mul hgC (circle_reflect hgC))
  refine ⟨halfNeg_band hY,?_⟩
  have hr2:r*r≤u:=by
    have hh:=mul_le_mul_of_nonneg_right hsmall hu
    dsimp [r,fixedRadius]
    nlinarith
  apply circle_weaken (hL _ hY _ hYc)
  have hm:=mul_le_mul_of_nonneg_left (add_le_add_left hr2 u) hC0
  change C*(u+r*r)≤r
  dsimp [r,fixedRadius] at *
  nlinarith

theorem fixedStep_diff_circle (s:Mode) (X:Laurent) (D:ℕ) (C u B:ℝ)
    (_hC:1≤C) (hsmall:8*C^2*u≤1) (hL:HalfCircleBound D C)
    (g h:Laurent) (hg:AntiBand D g) (hh:AntiBand D h)
    (hgC:CircleBound g (fixedRadius C u)) (hhC:CircleBound h (fixedRadius C u))
    (hDiff:CircleBound (g-h) B) :
    CircleBound (fixedStep s X g-fixedStep s X h) (B/2) := by
  let r:=fixedRadius C u
  have hB:=circle_nonneg hDiff
  have hband:Band D (g*reflect g-h*reflect h):=
    band_sub (antiBand_reflect_mul hg hg) (antiBand_reflect_mul hh hh)
  have he:g*reflect g-h*reflect h=(g-h)*reflect g+h*reflect (g-h):=by
    rw [reflect_sub];ring
  have hcircle:CircleBound (g*reflect g-h*reflect h) (B*r+r*B):=by
    rw [he]
    exact circle_add (circle_mul hDiff (circle_reflect hgC))
      (circle_mul hhC (circle_reflect hDiff))
  have hEq:fixedStep s X g-fixedStep s X h=
      halfNeg (-(g*reflect g-h*reflect h)):=by
    unfold fixedStep
    rw [←halfNeg_sub]
    congr 1
    ring
  rw [hEq]
  apply circle_weaken (hL _ (support_neg hband) _ (circle_neg hcircle))
  have hm:=mul_le_mul_of_nonneg_right hsmall hB
  change C*(B*r+r*B)≤B/2
  dsimp [r,fixedRadius]
  nlinarith

def spectralIter (s:Mode) (X:Laurent) : ℕ→Laurent
  | 0=>0
  | n+1=>fixedStep s X (spectralIter s X n)

theorem spectralIter_stays (s:Mode) (X:Laurent) (D:ℕ) (C u:ℝ)
    (hX:Band D X) (hXC:CircleBound X u) (hC:1≤C)
    (hsmall:8*C^2*u≤1) (hL:HalfCircleBound D C) (n:ℕ) :
    AntiBand D (spectralIter s X n) ∧ CircleBound (spectralIter s X n) (fixedRadius C u) := by
  induction n with
  | zero=>
    exact ⟨antiBand_zero D,circle_weaken circle_zero
      (fixedRadius_bounds C u hC (circle_nonneg hXC) hsmall).1⟩
  | succ n ih=>
    exact fixedStep_stays s X D C u hX hXC hC hsmall hL _ ih.1 ih.2

theorem spectralIter_diff (s:Mode) (X:Laurent) (D:ℕ) (C u:ℝ)
    (hX:Band D X) (hXC:CircleBound X u) (hC:1≤C)
    (hsmall:8*C^2*u≤1) (hL:HalfCircleBound D C) (n:ℕ) :
    CircleBound (spectralIter s X (n+1)-spectralIter s X n)
      (fixedRadius C u*(1/2:ℝ)^n) := by
  let r:=fixedRadius C u
  have hs:=spectralIter_stays s X D C u hX hXC hC hsmall hL
  induction n with
  | zero=>simpa [spectralIter,r] using (hs 1).2
  | succ n ih=>
    have h:=fixedStep_diff_circle s X D C u (r*(1/2:ℝ)^n)
      hC hsmall hL _ _ (hs (n+1)).1 (hs n).1 (hs (n+1)).2 (hs n).2 ih
    change CircleBound (fixedStep s X (spectralIter s X (n+1))-
       fixedStep s X (spectralIter s X n)) (r*(1/2:ℝ)^(n+1))
    rw [pow_succ]
    convert h using 1 <;> ring

private theorem spectralIter_cauchy (s:Mode) (X:Laurent) (D:ℕ) (C u:ℝ)
    (hX:Band D X) (hXC:CircleBound X u) (hC:1≤C)
    (hsmall:8*C^2*u≤1) (hL:HalfCircleBound D C) :
    CauchySeq (fun n=>wEmb (spectralIter s X n)) := by
  let r:=fixedRadius C u
  have hr:0≤r:=(fixedRadius_bounds C u hC (circle_nonneg hXC) hsmall).1
  let d:ℕ→ℝ:=fun n=>((D:ℝ)+1)*r*(1/2:ℝ)^n
  have hd:Summable d:=
    (summable_geometric_of_lt_one (by norm_num:0≤(1/2:ℝ)) (by norm_num)).mul_left _
  apply cauchySeq_of_dist_le_of_summable d _ hd
  intro n
  let p:=spectralIter s X (n+1)-spectralIter s X n
  have hs:=spectralIter_stays s X D C u hX hXC hC hsmall hL
  have hp:AntiBand D p:=antiBand_sub (hs (n+1)).1 (hs n).1
  have hc:CircleBound p (r*(1/2:ℝ)^n):=spectralIter_diff s X D C u hX hXC hC hsmall hL n
  have hcard:((supp p).card:ℝ)≤(D:ℝ)+1:=by exact_mod_cast antiBand_support_card hp
  rw [dist_comm,dist_eq_norm,←map_sub,norm_wEmb]
  change Wnorm p≤d n
  calc
    _ ≤ ((supp p).card:ℝ)*(r*(1/2:ℝ)^n):=circle_Wnorm_le hc
    _ ≤ ((D:ℝ)+1)*(r*(1/2:ℝ)^n):=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _:=by dsimp [d];ring

/-- A genuine finite fixed polynomial on the band. The limit is taken in
the complete actual Wiener algebra, with closed support, then recovered
as a finite Laurent polynomial. -/
theorem spectral_fixed (s:Mode) (X:Laurent) (D:ℕ) (C u:ℝ)
    (hX:Band D X) (hXC:CircleBound X u) (hC:1≤C)
    (hsmall:8*C^2*u≤1) (hL:HalfCircleBound D C) :
    ∃ g:Laurent,AntiBand D g ∧ CircleBound g (fixedRadius C u) ∧
      g=fixedStep s X g := by
  classical
  let seq:ℕ→Wiener:=fun n=>wEmb (spectralIter s X n)
  obtain ⟨x,hx⟩:=cauchySeq_tendsto_of_complete
    (spectralIter_cauchy s X D C u hX hXC hC hsmall hL)
  have hx':Tendsto seq atTop (𝓝 x):=hx
  have hs:=spectralIter_stays s X D C u hX hXC hC hsmall hL
  let S:Finset ℤ:=Finset.Icc (-(D:ℤ)) 0
  have hiter:∀ n:ℕ,WSupport (seq n) (fun k=>k∈S):=by
    intro n
    change WSupport (wEmb (spectralIter s X n)) (fun k=>k∈S)
    apply (wSupport_emb _ _).mpr
    intro k hk
    exact Finset.mem_Icc.mpr ((hs n).1 k hk)
  have hS:WSupport x (fun k=>k∈S):=
    (wSupport_closed _).mem_of_tendsto hx' (Filter.Eventually.of_forall hiter)
  let g:Laurent:=∑ k∈S,mono k (wcoef x k)
  have hg:wEmb g=x:=wSupport_finite x S hS
  have hgBand:AntiBand D g:=by
    change HasSupport g (fun k=>-(D:ℤ)≤k ∧ k≤0)
    apply (wSupport_emb g (fun k=>-(D:ℤ)≤k ∧ k≤0)).mp
    rw [hg]
    intro k hk
    apply hS k
    simpa only [S,Finset.mem_Icc] using hk
  have hgCirc:CircleBound g (fixedRadius C u):=by
    intro z hz
    have hnorm:=((weval_cont z hz).tendsto x).comp hx'
    have hnorm':Tendsto (fun n=>‖weval (seq n) z hz‖) atTop (𝓝 ‖weval x z hz‖):=hnorm.norm
    rw [←hg,weval_emb] at hnorm'
    apply le_of_tendsto' hnorm'
    intro n
    change ‖weval (wEmb (spectralIter s X n)) z hz‖≤_
    rw [weval_emb]
    exact (hs n).2 z hz
  let stepW:Wiener→Wiener:=fun y=>wHalfNeg (wEmb (signL s*X)-y*wreflect y)
  have hcont:Continuous stepW:=
    wHalfNeg_cont.comp (continuous_const.sub (continuous_id.mul wreflect_cont))
  have hStep (p:Laurent):stepW (wEmb p)=wEmb (fixedStep s X p):=by
    change wHalfNeg (wEmb (signL s*X)-wEmb p*wreflect (wEmb p))=_
    rw [wreflect_emb,←map_mul wEmb,←map_sub wEmb,wHalfNeg_emb] <;> rfl
  have hsuc:∀ n:ℕ,stepW (seq n)=seq (n+1):=by
    intro n
    exact hStep _
  have h1:Tendsto (fun n=>stepW (seq n)) atTop (𝓝 (stepW x)):=
    (hcont.tendsto x).comp hx'
  have h2:Tendsto (fun n=>stepW (seq n)) atTop (𝓝 x):=by
    have he:(fun n:ℕ=>stepW (seq n))=(fun n:ℕ=>seq (n+1)):=funext hsuc
    rw [he]
    exact hx'.comp (tendsto_add_atTop_nat 1)
  have hfixed:stepW x=x:=tendsto_nhds_unique h1 h2
  refine ⟨g,hgBand,hgCirc,?_⟩
  have hEq:wEmb (fixedStep s X g)=wEmb g:=by
    rw [←hStep,hg,hfixed]
  apply laurent_ext
  intro k
  have hh:=congrArg (fun y:Wiener=>wcoef y k) hEq
  rw [wcoef_emb,wcoef_emb] at hh
  exact hh.symm

/-- The fixed equation implies the literal compact/split spectral
factor identity, using Hermitian half-projection completeness. -/
theorem spectral_fixed_det (s:Mode) (X g:Laurent) (hX:reflect X=X)
    (hg:g=fixedStep s X g) :
    (1+g)*reflect (1+g)=1+signL s*X := by
  let Y:=signL s*X-g*reflect g
  have hY:reflect Y=Y:=by
    dsimp [Y]
    rw [reflect_sub,reflect_mul,reflect_signL,hX,reflect_mul,reflect_reflect]
    ring
  have hg':g=halfNeg Y:=hg
  have hsum:=halfNeg_complete Y hY
  rw [←hg'] at hsum
  rw [reflect_add,reflect_one]
  calc
    _ = 1+(g+reflect g)+g*reflect g:=by ring
    _ = _:=by rw [hsum];dsimp [Y];ring

theorem spectral_fixed_outer (s:Mode) (X g:Laurent) (D:ℕ) (r:ℝ)
    (hX:reflect X=X) (hg:AntiBand D g) (hgC:CircleBound g r) (hr:r<1)
    (hfix:g=fixedStep s X g) :
    FiniteOuter (1+g) ∧ ∃ v:Wiener,
      wEmb (1+g)*v=1 ∧ WSupport v (fun k=>k≤0) := by
  let Y:=signL s*X-g*reflect g
  have hY:reflect Y=Y:=by
    dsimp [Y]
    rw [reflect_sub,reflect_mul,reflect_signL,hX,reflect_mul,reflect_reflect]
    ring
  have hY0:star (coef Y 0)=coef Y 0:=by
    have he:=congrArg (fun p:Laurent=>coef p 0) hY
    rwa [coef_reflect,neg_zero] at he
  have hg0:coef g 0=coef Y 0/2:=by
    have h:=congrArg (fun p:Laurent=>coef p 0) hfix
    change coef g 0=coef (halfNeg Y) 0 at h
    simpa [halfNeg_coef] using h
  have hstar:star (coef g 0)=coef g 0:=by
    rw [hg0]
    change (starRingEnd ℂ) (coef Y 0/2)=coef Y 0/2
    rw [map_div₀]
    change star (coef Y 0)/(starRingEnd ℂ) (2:ℂ)=_
    rw [hY0,map_ofNat]
  have hreal:=star_self_real _ hstar
  have hbound:=coef_le_circle g r hgC 0
  rw [hreal,Complex.norm_real,Real.norm_eq_abs] at hbound
  let a0:ℝ:=1+(coef g 0).re
  have ha0:0<a0:=by dsimp [a0];linarith [(abs_le.mp hbound).1]
  have haConst:coef (1+g) 0=(a0:ℂ):=by
    rw [coef_add,coef_one,ite_eq_left rfl,hreal]
    simp [a0,Complex.ofReal_add]
  have hAnti:HasSupport (1+g) (fun k=>k≤0):=
    support_weaken (Q:=fun k=>k≤0) (antiBand_add (antiBand_one D) hg) (fun k hk=>hk.2)
  have hgs:WSupport (wEmb g) (fun k=>k≤0):=
    (wSupport_emb _ _).mpr (support_weaken (Q:=fun k=>k≤0) hg (fun k hk=>hk.2))
  have hW:WCircleBound (-wEmb g) r:=by
    intro z hz
    simpa only [weval_neg,norm_neg,weval_emb] using hgC z hz
  obtain ⟨v,hv,hvs⟩:=antiW_geom_inverse (-wEmb g) (wSupport_neg hgs) r hr hW
  have hv':wEmb (1+g)*v=1:=by
    simpa only [sub_neg_eq_add,map_add,map_one] using hv
  exact ⟨finite_outer_of_anti_inverse _ hAnti ⟨a0,ha0,haConst⟩ v hv' hvs,v,hv',hvs⟩

#print axioms spectral_fixed
#print axioms spectral_fixed_det
#print axioms spectral_fixed_outer
end BaxterNLFT
end
