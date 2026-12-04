module
public import NLFTStripCoeffs
public import NLFTGeometric

@[expose] public section
noncomputable section
namespace BaxterNLFT
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false

/-- Existence of the actual reciprocal as nonpositive-frequency
Wiener data, required at split-mode stripping steps. -/
def StripAntiInverse (p:LoopPair):Prop :=
  ∃ v:Wiener,wEmb p.a*v=1 ∧ WSupport v (fun k=>k≤0)

def stripQuotient (p:LoopPair)(N:ℕ)(v:Wiener):Wiener :=
  wmono (-(N:ℤ)) 1*wEmb p.b*v

lemma strip_wSupport_mono (k:ℤ)(c:ℂ)(P:ℤ→Prop)(hp:P k):
    WSupport (wmono k c) P := by
  intro j hj
  have hne:k≠j:=by intro h;exact hj (h ▸ hp)
  simp [hne]

lemma strip_wSupport_scalar (c:ℂ):WSupport (wscalar c) (fun k=>k≤0) := by
  exact strip_wSupport_mono 0 c _ (by decide)

lemma strip_a_anti (p:LoopPair)(N:ℕ)(hp:StripBand N p):
    WSupport (wEmb p.a) (fun k=>k≤0) := by
  apply (wSupport_emb _ _).mpr
  exact support_weaken hp.1 (fun _ h=>h.2)

lemma strip_shift_anti (p:LoopPair)(N:ℕ)(hp:StripBand N p):
    WSupport (wmono (-(N:ℤ)) 1*wEmb p.b) (fun k=>k≤0) := by
  have hM:WSupport (wmono (-(N:ℤ)) 1) (fun k=>k= -(N:ℤ)):=
    strip_wSupport_mono _ _ _ rfl
  have hB:WSupport (wEmb p.b) (fun k=>k≤(N:ℤ)) := by
    apply (wSupport_emb _ _).mpr
    exact support_weaken hp.2 (fun _ h=>h.2)
  exact wSupport_mul hM hB (fun i j hi hj=>by omega)

lemma strip_quotient_anti (p:LoopPair)(N:ℕ)(hp:StripBand N p)(v:Wiener)
    (hvS:WSupport v (fun k=>k≤0)):WSupport (stripQuotient p N v) (fun k=>k≤0) :=
  wSupport_mul (strip_shift_anti p N hp) hvS (fun i j hi hj=>by omega)

/-- The top quotient coefficient is exactly F_N, not a circle approximation. -/
theorem strip_quotient_const (p:LoopPair)(N:ℕ)(hp:StripBand N p)(h0:coef p.a 0≠0)
    (v:Wiener)(hv:wEmb p.a*v=1)(hvS:WSupport v (fun k=>k≤0)):
    wcoef (stripQuotient p N v) 0=stripAmplitude p N := by
  have he:=congrArg (fun x:Wiener=>wcoef x 0) hv
  rw [wcoef_mul_zero_nonpos (strip_a_anti p N hp) hvS,wcoef_emb,wcoef_one] at he
  have he':coef p.a 0*wcoef v 0=1:=by simpa using he
  have hv0:wcoef v 0=1/coef p.a 0:=(eq_div_iff h0).mpr (by simpa [mul_comm] using he')
  unfold stripQuotient
  rw [wcoef_mul_zero_nonpos (strip_shift_anti p N hp) hvS,wcoef_mono_mul,
    zero_sub,neg_neg,one_mul,wcoef_emb,hv0,stripAmplitude,mul_one_div]

lemma strip_ratio_lt_one (B:ℝ)(hB:0≤B):0≤B/Real.sqrt (1+B^2) ∧ B/Real.sqrt (1+B^2)<1 := by
  have hr:0<Real.sqrt (1+B^2):=Real.sqrt_pos.mpr (by positivity)
  refine ⟨div_nonneg hB hr.le,(div_lt_one hr).mpr ?_⟩
  apply (sq_lt_sq₀ hB hr.le).mp
  rw [Real.sq_sqrt (by positivity)]
  linarith

lemma strip_ratio_bound (a b B:ℝ)(ha:0≤a)(hb:0≤b)(hB:b≤B)
    (hd:a^2-b^2=1):b/a≤B/Real.sqrt (1+B^2) := by
  have hAp:0<a:=by nlinarith [sq_nonneg b]
  have hB0:0≤B:=hb.trans hB
  have hroot:0<Real.sqrt (1+B^2):=Real.sqrt_pos.mpr (by positivity)
  apply (div_le_div_iff₀ hAp hroot).mpr
  apply (sq_le_sq₀ (mul_nonneg hb hroot.le) (mul_nonneg hB0 ha)).mp
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),show a^2=1+b^2 by linarith]
  have hsq:b^2≤B^2:=pow_le_pow_left₀ hb hB _
  nlinarith

/-- Split determinant and the true reciprocal give a strict uniform
circle contraction of the anti-analytic top quotient. -/
theorem strip_quotient_circle (p:LoopPair)(N:ℕ)(hd:pairDet .split p=1)
    (v:Wiener)(hv:wEmb p.a*v=1):
    WCircleBound (stripQuotient p N v) (Wnorm p.b/Real.sqrt (1+(Wnorm p.b)^2)) := by
  intro z hz
  let a:=evalL p.a z (norm_one_ne_zero hz)
  let b:=evalL p.b z (norm_one_ne_zero hz)
  have hdet:‖a‖^2-‖b‖^2=1:=by
    have he:=eval_pairDet .split p z hz hd
    simp only [signR_split,one_mul] at he
    exact he
  have hvE:=congrArg (fun x:Wiener=>weval x z hz) hv
  rw [weval_mul,weval_emb,weval_one] at hvE
  change a*weval v z hz=1 at hvE
  have ha:a≠0:=by intro he;rw [he,zero_mul] at hvE;exact zero_ne_one hvE
  have hvv:weval v z hz=1/a:=(eq_div_iff ha).mpr (by simpa [mul_comm] using hvE)
  have hu:‖weval (stripQuotient p N v) z hz‖=‖b‖/‖a‖ := by
    unfold stripQuotient
    rw [weval_mul,weval_mul,weval_mono,weval_emb]
    change ‖1*z^(-(N:ℤ))*b*weval v z hz‖=_
    rw [hvv,norm_mul,norm_mul,norm_mul,norm_one,norm_zpow,hz,one_zpow,one_mul,one_mul,norm_div,norm_one,
      mul_one_div]
  rw [hu]
  exact strip_ratio_bound ‖a‖ ‖b‖ (Wnorm p.b) (norm_nonneg _) (norm_nonneg _) (eval_norm_le p.b z hz) hdet

theorem strip_split_amplitude_bound (p:LoopPair)(N:ℕ)(hp:StripBand N p)
    (hd:pairDet .split p=1)(h0:coef p.a 0≠0)(v:Wiener)
    (hv:wEmb p.a*v=1)(hvS:WSupport v (fun k=>k≤0)):
    ‖stripAmplitude p N‖≤Wnorm p.b/Real.sqrt (1+(Wnorm p.b)^2) := by
  rw [←strip_quotient_const p N hp h0 v hv hvS]
  exact wcoef_le_circle (stripQuotient p N v) _ (strip_quotient_circle p N hd v hv) 0

theorem strip_admissible (s:Mode)(p:LoopPair)(N:ℕ)(hp:StripBand N p)
    (hd:pairDet s p=1)(h0:coef p.a 0≠0)(hInv:s=.split→StripAntiInverse p):
    Admissible s (stripAmplitude p N) := by
  cases s with
  | compact=>exact admissible_compact _
  | split=>
    rw [admissible_split_iff]
    obtain ⟨v,hv,hvS⟩:=hInv rfl
    exact (strip_split_amplitude_bound p N hp hd h0 v hv hvS).trans_lt
      (strip_ratio_lt_one _ (Wnorm_nonneg _)).2

lemma strip_mono_as_scalar (k:ℤ)(c:ℂ):wmono k c=wscalar c*wmono k 1 := by
  change wEmb (mono k c)=wEmb (scalar c)*wEmb (mono k 1)
  rw [←map_mul wEmb]
  unfold scalar
  rw [mono_mul_mono,zero_add,mul_one]

lemma strip_wscalar_mul (a b:ℂ):wscalar a*wscalar b=wscalar (a*b) := by
  change wEmb (scalar a)*wEmb (scalar b)=wEmb (scalar (a*b))
  rw [←map_mul wEmb,scalar_mul_scalar]

/-- The split-mode peeled diagonal retains its actual anti-analytic
inverse: a'=lambda a (1-conj(F) u), with the new factor a genuine
strict circle contraction. This is not a formal polynomial division. -/
theorem strip_split_inverse (p:LoopPair)(N:ℕ)(hp:StripBand N p)
    (hd:pairDet .split p=1)(h0:coef p.a 0≠0)(hInv:StripAntiInverse p):
    StripAntiInverse (stripPair .split p N) := by
  obtain ⟨v,hv,hvS⟩:=hInv
  let F:=stripAmplitude p N
  let L:ℂ:=(normalizer .split F:ℂ)
  let u:=stripQuotient p N v
  let r:=Wnorm p.b/Real.sqrt (1+(Wnorm p.b)^2)
  have hr:0≤r ∧ r<1:=strip_ratio_lt_one _ (Wnorm_nonneg _)
  have hF:‖F‖≤r:=strip_split_amplitude_bound p N hp hd h0 v hv hvS
  have hFa:Admissible .split F:=(admissible_split_iff F).mpr (hF.trans_lt hr.2)
  have hL:L≠0:=by
    dsimp [L]
    exact_mod_cast (normalizer_pos .split F hFa).ne'
  let x:=star F • u
  have hxS:WSupport x (fun k=>k≤0):=
    wSupport_smul (strip_quotient_anti p N hp v hvS) _
  have hxC:WCircleBound x (‖F‖*r) := by
    intro z hz
    change ‖weval (star F • u) z hz‖≤_
    rw [weval_smul,norm_mul,norm_star]
    exact mul_le_mul_of_nonneg_left (strip_quotient_circle p N hd v hv z hz) (norm_nonneg _)
  have hxr:‖F‖*r<1 := by
    have hh:=mul_le_mul_of_nonneg_right hF hr.1
    have hs:r^2<1:=by nlinarith [hr.1,hr.2]
    nlinarith
  obtain ⟨w,hw,hwS⟩:=antiW_geom_inverse x hxS _ hxr hxC
  have hu:wEmb p.a*u=wmono (-(N:ℤ)) 1*wEmb p.b := by
    change wEmb p.a*(wmono (-(N:ℤ)) 1*wEmb p.b*v)=_
    calc
      _ = (wEmb p.a*v)*(wmono (-(N:ℤ)) 1*wEmb p.b):=by ring
      _ = _:=by rw [hv,one_mul]
  have hx:wEmb p.a*x=wEmb p.b*wmono (-(N:ℤ)) (star F) := by
    change wEmb p.a*(star F • u)=_
    rw [wscalar_smul,strip_mono_as_scalar]
    calc
      _ = wscalar (star F)*(wEmb p.a*u):=by ring
      _ = _:=by rw [hu];ring
  have hA:wEmb (stripPair .split p N).a=wscalar L*wEmb p.a*(1-x) := by
    rw [strip_a_formula]
    change wEmb (scalar L*(p.a-scalar (signR .split:ℂ)*(p.b*mono (-(N:ℤ)) (star F))))=_
    rw [signR_split,Complex.ofReal_one,scalar_one,one_mul,map_mul,map_sub,map_mul]
    change wscalar L*(wEmb p.a-wEmb p.b*wmono (-(N:ℤ)) (star F))=_
    rw [←hx]
    ring
  let v':=wscalar L⁻¹*w*v
  have hS0:WSupport (wscalar L⁻¹*w) (fun k=>k≤0) :=
    wSupport_mul (strip_wSupport_scalar L⁻¹) hwS (fun i j hi hj=>by omega)
  have hS':WSupport v' (fun k=>k≤0) :=
    wSupport_mul hS0 hvS (fun i j hi hj=>by omega)
  refine ⟨v',?_,hS'⟩
  rw [hA]
  change wscalar L*wEmb p.a*(1-x)*(wscalar L⁻¹*w*v)=1
  calc
    _=(wscalar L*wscalar L⁻¹)*(wEmb p.a*v)*((1-x)*w):=by ring
    _=1:=by rw [strip_wscalar_mul,mul_inv_cancel₀ hL,wscalar_one,hv,hw,mul_one,mul_one]

#print axioms strip_quotient_const
#print axioms strip_quotient_circle
#print axioms strip_admissible
#print axioms strip_split_inverse
end BaxterNLFT
end
