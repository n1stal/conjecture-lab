module
public import NLFTOuterCanonical
public import NLFTGeometric

@[expose] public section
noncomputable section
namespace BaxterNLFT
open scoped BigOperators Topology
open NormedSpace Filter
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false

local instance wienerNormedRatFinite : NormedAlgebra ℚ Wiener := NormedAlgebra.restrictScalars ℚ ℂ Wiener

private lemma finite_band (p:Laurent) : ∃ D:ℕ,Band D p := by
  let D:ℕ:=(supp p).sup Int.natAbs
  refine ⟨D,?_⟩
  intro k hk
  have h:=Finset.le_sup (f:=Int.natAbs) hk
  exact ⟨by dsimp [D];omega,by dsimp [D];omega⟩

theorem bilateral_band_pow {D:ℕ}{p:Laurent} (hp:Band D p) (n:ℕ) :
    Band (D*n) (p^n) := by
  induction n with
  | zero=>
    rw [Nat.mul_zero,pow_zero]
    exact support_one _ (by norm_num)
  | succ n ih=>
    rw [Nat.mul_succ,pow_succ]
    exact support_mul ih hp (fun i j hi hj=>by push_cast at *;omega)

/-- The literal logarithm series is absolutely summable for any finite
datum with strict circle cap, even if its Wiener norm exceeds one. -/
theorem compactLog_summable_finite (b:Laurent) (δ:ℝ)
    (hb:CircleBound b δ) (hδ:δ<1) : Summable (compactLogTerm (wEmb b)) := by
  let X:=b*reflect b
  let r:ℝ:=δ^2
  have hδ0:=circle_nonneg hb
  have hr0:0≤r:=by dsimp [r];positivity
  have hr1:r<1:=by dsimp [r];nlinarith
  have hXC:CircleBound X r:=by
    dsimp [X,r]
    simpa only [pow_two] using circle_mul hb (circle_reflect hb)
  obtain ⟨D,hD⟩:=finite_band X
  let major:ℕ→ℝ:=fun n=>((2*D+1:ℕ):ℝ)*((n:ℝ)+1)*r^n
  have hs:Summable major:=by
    convert (weighted_geom_summable 1 r hr0 hr1).mul_left ((2*D+1:ℕ):ℝ) using 1
    ext n
    dsimp [major]
    push_cast
    ring
  apply Summable.of_norm_bounded hs
  intro n
  have hpow:logSymbol (wEmb b)^(n+1)=wEmb (X^(n+1)):=by
    unfold logSymbol X
    rw [wreflect_emb,←map_mul wEmb,←map_pow wEmb]
  unfold compactLogTerm
  rw [norm_smul,norm_neg,norm_div,norm_one,Complex.norm_natCast,hpow,norm_wEmb]
  have hn:1≤((n+1:ℕ):ℝ):=by exact_mod_cast Nat.succ_pos n
  have hq:1/((n+1:ℕ):ℝ)≤1:=(div_le_one (by positivity)).mpr hn
  have hcard:((supp (X^(n+1))).card:ℝ)≤((2*(D*(n+1))+1:ℕ):ℝ):=by
    exact_mod_cast band_support_card (bilateral_band_pow hD (n+1))
  have hW:Wnorm (X^(n+1))≤((2*(D*(n+1))+1:ℕ):ℝ)*r^(n+1):=
    (circle_Wnorm_le (circle_pow hXC (n+1))).trans
      (mul_le_mul_of_nonneg_right hcard (pow_nonneg hr0 _))
  have hcount:((2*(D*(n+1))+1:ℕ):ℝ)≤((2*D+1:ℕ):ℝ)*((n:ℝ)+1):=by
    push_cast
    nlinarith [show 0≤(D:ℝ) by positivity,show 0≤(n:ℝ) by positivity]
  have hR:r^(n+1)≤r^n:=by
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg hr0 _) hr1.le
  calc
    _ ≤ Wnorm (X^(n+1)):=mul_le_of_le_one_left (Wnorm_nonneg _) hq
    _ ≤ _:=hW
    _ ≤ major n:=mul_le_mul hcount hR (pow_nonneg hr0 _) (by positivity)

private lemma compactLog_reflect_summable (b:Wiener)
    (hs:Summable (compactLogTerm b)) : wreflect (compactLog b)=compactLog b := by
  unfold compactLog
  rw [(hs.hasSum.map wreflect wreflect_cont).tsum_eq.symm]
  apply tsum_congr
  intro n
  change wreflect (compactLogTerm b n)=compactLogTerm b n
  unfold compactLogTerm
  rw [wreflect_smul]
  have hr:star (-(1/((n+1:ℕ):ℂ)))= -(1/((n+1:ℕ):ℂ)):=by simp
  rw [hr]
  have hpow:wreflect ((logSymbol b)^(n+1))=(wreflect (logSymbol b))^(n+1):=
    map_pow wreflectHom _ _
  rw [hpow,logSymbol_reflect]

private theorem compactLog_eval_summable (b:Wiener)
    (hs:Summable (compactLogTerm b)) (z:ℂ) (hz:‖z‖=1)
    (hcap:‖weval b z hz‖<1) :
    weval (compactLog b) z hz=(Real.log (1-‖weval b z hz‖^2):ℂ) := by
  let t:ℝ:=‖weval b z hz‖^2
  have ht0:0≤t:=sq_nonneg _
  have ht1:t<1:=by
    dsimp [t]
    nlinarith [norm_nonneg (weval b z hz)]
  have hS:weval (logSymbol b) z hz=(t:ℂ):=by
    unfold logSymbol
    rw [weval_mul,weval_reflect,complex_mul_star_normsq]
  unfold compactLog
  rw [weval_tsum _ hs]
  have hr:=Real.hasSum_pow_div_log_of_abs_lt_one (x:=t) (by rwa [abs_of_nonneg ht0])
  have hneg:HasSum (fun n:ℕ=> -(t^(n+1)/((n+1:ℕ):ℝ))) (Real.log (1-t)):=by
    simpa only [neg_neg,Nat.cast_add,Nat.cast_one] using hr.neg
  have hc:=Complex.ofRealCLM.hasSum hneg
  calc
    _ = ∑' n:ℕ,((-(t^(n+1)/((n+1:ℕ):ℝ)):ℝ):ℂ) := by
      apply tsum_congr
      intro n
      unfold compactLogTerm
      rw [weval_smul,show weval ((logSymbol b)^(n+1)) z hz=
        (weval (logSymbol b) z hz)^(n+1) from map_pow (wevalHom z hz) _ _,hS]
      push_cast
      ring
    _ = _:=hc.tsum_eq

theorem compactLog_reflect_finite (b:Laurent) (δ:ℝ)
    (hb:CircleBound b δ) (hδ:δ<1) :
    wreflect (compactLog (wEmb b))=compactLog (wEmb b) :=
  compactLog_reflect_summable _ (compactLog_summable_finite b δ hb hδ)

theorem compactLog_eval_finite (b:Laurent) (δ:ℝ)
    (hb:CircleBound b δ) (hδ:δ<1) (z:ℂ) (hz:‖z‖=1) :
    weval (compactLog (wEmb b)) z hz=(Real.log (1-‖weval (wEmb b) z hz‖^2):ℂ) := by
  apply compactLog_eval_summable _ (compactLog_summable_finite b δ hb hδ)
  rw [weval_emb]
  exact (hb z hz).trans_lt hδ

/-- Same actual canonical outer factor and determinant on the strict
circle-cap region of finite data, with no small-Wiener premise. -/
theorem canonical_det_finite (b:Laurent) (δ:ℝ)
    (hb:CircleBound b δ) (hδ:δ<1) :
    canonicalOuter (wEmb b)*wreflect (canonicalOuter (wEmb b))=
      1-wEmb b*wreflect (wEmb b) := by
  unfold canonicalOuter
  rw [wreflect_exp,←NormedSpace.exp_add_of_commute (Commute.all _ _),
    wHalfNeg_complete _ (compactLog_reflect_finite b δ hb hδ)]
  apply weval_ext
  intro z hz
  rw [weval_exp,compactLog_eval_finite b δ hb hδ z hz,
    weval_sub,weval_one,weval_mul,weval_reflect,complex_mul_star_normsq]
  have ht:0<1-‖weval (wEmb b) z hz‖^2:=by
    have h:‖weval (wEmb b) z hz‖<1:=by rw [weval_emb];exact (hb z hz).trans_lt hδ
    nlinarith [norm_nonneg (weval (wEmb b) z hz)]
  rw [←Complex.ofReal_exp,Real.exp_log ht]
  push_cast
  ring

theorem canonical_const_finite (b:Laurent) (δ:ℝ)
    (hb:CircleBound b δ) (hδ:δ<1) :
    wcoef (canonicalOuter (wEmb b)) 0=(outerA0 (wEmb b):ℂ) := by
  unfold canonicalOuter outerA0
  rw [wExp_const _ (wHalfNeg_support _),
    halfNeg_zero_real _ (compactLog_reflect_finite b δ hb hδ),
    ←Complex.ofReal_exp,Complex.ofReal_re]

theorem canonicalInverse_const_finite (b:Laurent) (δ:ℝ)
    (hb:CircleBound b δ) (hδ:δ<1) :
    wcoef (canonicalInverse (wEmb b)) 0=(1/(outerA0 (wEmb b):ℝ):ℂ) := by
  let B:=wEmb b
  have hh:=congrArg (fun x:Wiener=>wcoef x 0) (canonical_inverse B)
  rw [wcoef_mul_zero_nonpos (canonical_support B) (canonicalInverse_support B),
    canonical_const_finite b δ hb hδ,wcoef_one,ite_eq_left rfl] at hh
  have hN:(outerA0 B:ℂ)≠0:=by exact_mod_cast (outerA0_pos B).ne'
  apply mul_left_cancel₀ hN
  calc
    _ = 1:=hh
    _ = _:=by
      change (1:ℂ)=(outerA0 B:ℂ)*(1/(outerA0 B:ℝ):ℂ)
      field_simp [hN]

/-- Positive normalization and actual anti-analytic inverses force
uniqueness of the full physical normalized compact spectral factor. -/
theorem normalized_finite_factor_unique (b:Laurent) (δ:ℝ)
    (hb:CircleBound b δ) (hδ:δ<1) (a v:Wiener)
    (ha:WSupport a (fun k=>k≤0)) (hv:WSupport v (fun k=>k≤0))
    (hInv:a*v=1)
    (hDet:a*wreflect a=1-wEmb b*wreflect (wEmb b))
    (hA0:∃ c:ℝ,0<c ∧ wcoef a 0=(c:ℂ)) :
    a=canonicalOuter (wEmb b) := by
  let B:=wEmb b
  let A:=canonicalOuter B
  let V:=canonicalInverse B
  let q:=a*V
  let r:=v*A
  have hAV:A*V=1:=canonical_inverse B
  have hA:WSupport A (fun k=>k≤0):=canonical_support B
  have hV:WSupport V (fun k=>k≤0):=canonicalInverse_support B
  have hq:WSupport q (fun k=>k≤0):=wSupport_mul ha hV (fun i j hi hj=>by omega)
  have hr:WSupport r (fun k=>k≤0):=wSupport_mul hv hA (fun i j hi hj=>by omega)
  have hqr:q*r=1:=by
    dsimp [q,r]
    calc
      _ = (a*v)*(A*V):=by ring
      _ = _:=by rw [hInv,hAV,mul_one]
  have hAD:A*wreflect A=1-B*wreflect B:=canonical_det_finite b δ hb hδ
  have hqD:q*wreflect q=1:=by
    calc
      _ = (a*wreflect a)*(V*wreflect V):=by dsimp [q];rw [wreflect_mul];ring
      _ = (A*wreflect A)*(V*wreflect V):=by rw [hAD,hDet]
      _ = (A*V)*wreflect (A*V):=by rw [wreflect_mul];ring
      _ = _:=by rw [hAV,wreflect_one,mul_one]
  have hreflect:wreflect q=r:=by
    calc
      _ = wreflect q*(q*r):=by rw [hqr,mul_one]
      _ = (q*wreflect q)*r:=by ring
      _ = _:=by rw [hqD,one_mul]
  have hqPos:WSupport q (fun k=>0≤k):=by
    have ht:=wSupport_reflect hr
    rw [←hreflect,wreflect_involutive] at ht
    exact wSupport_weaken ht (fun k hk=>by omega)
  have hconst:q=wscalar (wcoef q 0):=by
    apply wcoef_ext
    intro k
    rw [wcoef_wscalar]
    by_cases hz:k=0
    · subst k;simp
    · have hz':(0:ℤ)≠k:=Ne.symm hz
      rw [ite_eq_right hz']
      rcases lt_trichotomy k 0 with hn|he|hp
      · exact hqPos k (by omega)
      · exact (hz he).elim
      · exact hq k (by omega)
  obtain ⟨c,hc,hc0⟩:=hA0
  let t:ℝ:=c/outerA0 B
  have ht:0<t:=div_pos hc (outerA0_pos B)
  have hq0:wcoef q 0=(t:ℂ):=by
    dsimp [q,t,V]
    rw [wcoef_mul_zero_nonpos ha (canonicalInverse_support B),hc0,
      canonicalInverse_const_finite b δ hb hδ]
    push_cast
    ring
  have hqScalar:q=wscalar (t:ℂ):=by rwa [hq0] at hconst
  have hEval:=congrArg (fun y:Wiener=>weval y 1 (by simp)) hqD
  rw [hqScalar,weval_mul,weval_reflect,weval_scalar,weval_one,complex_mul_star_normsq] at hEval
  have ht2:t^2=1:=by
    have he:‖(t:ℂ)‖^2=1:=by exact_mod_cast hEval
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht] using he
  have ht1:t=1:=by
    have he:(t-1)*(t+1)=0:=by nlinarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (by positivity))
  have hqOne:q=1:=by rw [hqScalar,ht1,Complex.ofReal_one,wscalar_one]
  calc
    a = q*A:=by dsimp [q];rw [mul_assoc,mul_comm V A,hAV,mul_one]
    _ = A:=by rw [hqOne,one_mul]

/-- Actual finite compact transformed pair has the same canonical
outer as the all-infinite lower-radius model. -/
theorem finite_pair_canonical (p:LoopPair) (δ:ℝ)
    (hb:CircleBound p.b δ) (hδ:δ<1)
    (hOuter:FiniteOuter p.a) (hDet:pairDet .compact p=1)
    (v:Wiener) (hv:wEmb p.a*v=1) (hvs:WSupport v (fun k=>k≤0)) :
    wEmb p.a=canonicalOuter (wEmb p.b) := by
  have hraw:p.a*reflect p.a=1-p.b*reflect p.b:=by
    have hh:pairDet .compact p=p.a*reflect p.a+p.b*reflect p.b:=by simp [pairDet]
    rw [hh] at hDet
    linear_combination hDet
  have hW:=congrArg wEmb hraw
  simp only [map_mul,map_sub,map_one,←wreflect_emb] at hW
  have h0:∃ c:ℝ,0<c ∧ wcoef (wEmb p.a) 0=(c:ℂ):=by
    simpa only [wcoef_emb] using hOuter.2.1
  exact normalized_finite_factor_unique p.b δ hb hδ _ v
    ((wSupport_emb _ _).mpr hOuter.1) hvs hv hW h0

#print axioms compactLog_summable_finite
#print axioms canonical_det_finite
#print axioms canonical_const_finite
#print axioms canonicalInverse_const_finite
#print axioms normalized_finite_factor_unique
#print axioms finite_pair_canonical
end BaxterNLFT
end
