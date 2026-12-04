module
public import NLFTCircle
public import NLFTSupport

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

/-- The actual finite native support before removing the largest
index N. -/
def StripBand (N:ℕ)(p:LoopPair):Prop :=
  HasSupport p.a (fun k=>-(N:ℤ)≤k ∧ k≤0) ∧
  HasSupport p.b (fun k=>0≤k ∧ k≤(N:ℤ))

def StripPositive (p:LoopPair):Prop := ∃ A:ℝ,0<A ∧ coef p.a 0=(A:ℂ)

lemma strip_const_ne (p:LoopPair)(hp:StripPositive p):coef p.a 0≠0 := by
  obtain ⟨A,hA,he⟩:=hp
  rw [he]
  exact_mod_cast hA.ne'

def stripAmplitude (p:LoopPair)(N:ℕ):ℂ := coef p.b (N:ℤ)/coef p.a 0

lemma stripAmplitude_mul_const (p:LoopPair)(N:ℕ)(h0:coef p.a 0≠0):
    stripAmplitude p N*coef p.a 0=coef p.b (N:ℤ) := by
  unfold stripAmplitude
  exact div_mul_cancel₀ _ h0

/-- Right removal of the literal highest-index normalized transfer. -/
def stripPair (s:Mode)(p:LoopPair)(N:ℕ):LoopPair :=
  pairMul s p (pairInv (transfer s (N:ℤ) (stripAmplitude p N)))

theorem strip_a_coef (s:Mode)(p:LoopPair)(N:ℕ)(k:ℤ):
    coef (stripPair s p N).a k=
      (normalizer s (stripAmplitude p N):ℂ)*
        (coef p.a k-(signR s:ℂ)*star (stripAmplitude p N)*coef p.b (k+(N:ℤ))) := by
  let F:=stripAmplitude p N
  let L:ℂ:=(normalizer s F:ℂ)
  have hL:star L=L:=by simp [L]
  change coef (p.a*reflect (scalar L)+signL s*p.b*reflect (-mono (N:ℤ) (L*F))) k=_
  rw [reflect_scalar,hL,reflect_neg,reflect_mono,mul_neg,coef_add,coef_mul_scalar,
    coef_neg,coef_mul_mono,show k-(-(N:ℤ))=k+(N:ℤ) by omega]
  unfold signL
  rw [coef_scalar_mul,star_mul,hL,←sub_eq_add_neg]
  change coef p.a k*L-((signR s:ℂ)*coef p.b (k+(N:ℤ)))*(star F*L)=_
  change _=L*(coef p.a k-(signR s:ℂ)*star F*coef p.b (k+(N:ℤ)))
  ring

theorem strip_b_coef (s:Mode)(p:LoopPair)(N:ℕ)(k:ℤ):
    coef (stripPair s p N).b k=
      (normalizer s (stripAmplitude p N):ℂ)*
        (coef p.b k-stripAmplitude p N*coef p.a (k-(N:ℤ))) := by
  let F:=stripAmplitude p N
  let L:ℂ:=(normalizer s F:ℂ)
  change coef (p.a*(-mono (N:ℤ) (L*F))+p.b*reflect (reflect (scalar L))) k=_
  rw [reflect_reflect,mul_neg,coef_add,coef_neg,coef_mul_mono,coef_mul_scalar]
  change -(coef p.a (k-(N:ℤ))*(L*F))+coef p.b k*L=L*(coef p.b k-F*coef p.a (k-(N:ℤ)))
  ring

lemma strip_a_formula (s:Mode)(p:LoopPair)(N:ℕ):
    (stripPair s p N).a = scalar (normalizer s (stripAmplitude p N):ℂ)*
      (p.a-scalar (signR s:ℂ)*(p.b*mono (-(N:ℤ)) (star (stripAmplitude p N)))) := by
  apply laurent_ext
  intro k
  rw [strip_a_coef,coef_scalar_mul,coef_sub,coef_scalar_mul,coef_mul_mono,
    show k-(-(N:ℤ))=k+(N:ℤ) by omega]
  ring

lemma strip_b_formula (s:Mode)(p:LoopPair)(N:ℕ):
    (stripPair s p N).b = scalar (normalizer s (stripAmplitude p N):ℂ)*
      (p.b-p.a*mono (N:ℤ) (stripAmplitude p N)) := by
  apply laurent_ext
  intro k
  rw [strip_b_coef,coef_scalar_mul,coef_sub,coef_mul_mono]
  ring

lemma inverse_pair_det (s:Mode)(p:LoopPair):pairDet s (pairInv p)=pairDet s p := by
  cases s <;> simp [pairDet,pairInv] <;> ring

theorem strip_det (s:Mode)(p:LoopPair)(N:ℕ)(hd:pairDet s p=1)
    (hF:Admissible s (stripAmplitude p N)):
    pairDet s (stripPair s p N)=1 := by
  unfold stripPair
  rw [pairDet_mul,hd,inverse_pair_det,transfer_det s _ _ hF,one_mul]

theorem strip_reconstruct (s:Mode)(p:LoopPair)(N:ℕ)(hF:Admissible s (stripAmplitude p N)):
    pairMul s (stripPair s p N) (transfer s (N:ℤ) (stripAmplitude p N))=p := by
  unfold stripPair
  rw [pairMul_assoc,pairInv_left s _ (transfer_det s _ _ hF),pairMul_one]

/-- The extreme diagonal coefficient contains only its actual lowest
and constant coefficient. -/
lemma strip_extreme_a (p:LoopPair)(N:ℕ)(h:StripBand N p):
    coef (p.a*reflect p.a) (-(N:ℤ))=coef p.a (-(N:ℤ))*star (coef p.a 0) := by
  rw [coef_mul_left,Finset.sum_eq_single (-(N:ℤ))]
  · rw [sub_self,coef_reflect,neg_zero]
  · intro i hi hne
    have hb:=h.1 i hi
    have hz:coef p.a ((N:ℤ)+i)=0:=coef_zero_of_support h.1 (by omega)
    rw [coef_reflect,show -(-(N:ℤ)-i)=(N:ℤ)+i by omega,hz,star_zero,mul_zero]
  · intro hnot
    simp [coef_eq_zero_of_notMem hnot]

/-- The extreme off-diagonal autocorrelation likewise has only
the first and last coefficient. -/
lemma strip_extreme_b (p:LoopPair)(N:ℕ)(h:StripBand N p):
    coef (p.b*reflect p.b) (-(N:ℤ))=coef p.b 0*star (coef p.b (N:ℤ)) := by
  rw [coef_mul_left,Finset.sum_eq_single 0]
  · rw [sub_zero,coef_reflect,neg_neg]
  · intro i hi hne
    have hb:=h.2 i hi
    have hz:coef p.b ((N:ℤ)+i)=0:=coef_zero_of_support h.2 (by omega)
    rw [coef_reflect,show -(-(N:ℤ)-i)=(N:ℤ)+i by omega,hz,star_zero,mul_zero]
  · intro hnot
    simp [coef_eq_zero_of_notMem hnot]

lemma strip_det_extreme (s:Mode)(p:LoopPair)(N:ℕ)(hN:0<N)(h:StripBand N p)
    (hd:pairDet s p=1):
    coef p.a (-(N:ℤ))*star (coef p.a 0)=
      (signR s:ℂ)*coef p.b 0*star (coef p.b (N:ℤ)) := by
  have he:=congrArg (fun q:Laurent=>coef q (-(N:ℤ))) hd
  change coef (p.a*reflect p.a-signL s*p.b*reflect p.b) (-(N:ℤ))=
    coef (1:Laurent) (-(N:ℤ)) at he
  rw [show signL s*p.b*reflect p.b=signL s*(p.b*reflect p.b) by ring,
    coef_sub,strip_extreme_a p N h,show signL s=scalar (signR s:ℂ) from rfl,
    coef_scalar_mul,strip_extreme_b p N h,coef_one] at he
  have hn:(0:ℤ)≠ -(N:ℤ):=by omega
  rw [ite_eq_right hn] at he
  have hh:=sub_eq_zero.mp he
  rw [mul_assoc]
  exact hh

lemma strip_lowest_a (s:Mode)(p:LoopPair)(N:ℕ)(hN:0<N)(h:StripBand N p)
    (hd:pairDet s p=1)(h0:coef p.a 0≠0):
    coef p.a (-(N:ℤ))=(signR s:ℂ)*star (stripAmplitude p N)*coef p.b 0 := by
  have hs:star (stripAmplitude p N)*star (coef p.a 0)=star (coef p.b (N:ℤ)) := by
    calc
      _=star (stripAmplitude p N*coef p.a 0):=by rw [star_mul,mul_comm]
      _=_:=congrArg star (stripAmplitude_mul_const p N h0)
  have hstar:star (coef p.a 0)≠0:=by simpa using h0
  apply mul_right_cancel₀ hstar
  calc
    _=(signR s:ℂ)*coef p.b 0*star (coef p.b (N:ℤ)):=strip_det_extreme s p N hN h hd
    _=_:=by rw [←hs];ring

/-- Both extremal terms really disappear: no assumed inverse scattering
or formal support shortcut. -/
theorem strip_band_step (s:Mode)(p:LoopPair)(N:ℕ)(h:StripBand (N+1) p)
    (hd:pairDet s p=1)(h0:coef p.a 0≠0):
    StripBand N (stripPair s p (N+1)) := by
  constructor
  · intro k hk
    by_contra hbad
    apply (mem_supp_iff _ _).mp hk
    rw [strip_a_coef]
    by_cases he:k= -((N+1:ℕ):ℤ)
    · rw [he,neg_add_cancel,strip_lowest_a s p (N+1) (by omega) h hd h0,sub_self,mul_zero]
    · have ha:coef p.a k=0:=coef_zero_of_support h.1 (by omega)
      have hb:coef p.b (k+((N+1:ℕ):ℤ))=0:=coef_zero_of_support h.2 (by omega)
      rw [ha,hb,mul_zero,sub_zero,mul_zero]
  · intro k hk
    by_contra hbad
    apply (mem_supp_iff _ _).mp hk
    rw [strip_b_coef]
    by_cases he:k=((N+1:ℕ):ℤ)
    · rw [he,sub_self,stripAmplitude_mul_const p (N+1) h0,sub_self,mul_zero]
    · have ha:coef p.a (k-((N+1:ℕ):ℤ))=0:=coef_zero_of_support h.1 (by omega)
      have hb:coef p.b k=0:=coef_zero_of_support h.2 (by omega)
      rw [ha,hb,mul_zero,sub_self,mul_zero]

lemma coeff_star_mul_self (c:ℂ):star c*c=((‖c‖^2:ℝ):ℂ) := by
  rw [mul_comm,Complex.ofReal_pow]
  exact Complex.mul_conj' c

/-- The new normalizer is exactly a0/lambda and remains positive. -/
theorem strip_const_formula (s:Mode)(p:LoopPair)(N:ℕ)(A:ℝ)(hA:0<A)
    (ha:coef p.a 0=(A:ℂ))(hF:Admissible s (stripAmplitude p N)):
    coef (stripPair s p N).a 0=((A/normalizer s (stripAmplitude p N):ℝ):ℂ) := by
  let F:=stripAmplitude p N
  let L:ℝ:=normalizer s F
  have h0:coef p.a 0≠0:=strip_const_ne p ⟨A,hA,ha⟩
  have hmul:F*coef p.a 0=coef p.b (N:ℤ):=stripAmplitude_mul_const p N h0
  have hLp:0<L:=normalizer_pos s F hF
  have hLn:(L:ℂ)≠0:=by exact_mod_cast hLp.ne'
  have hLs:((L:ℂ)^2)*(1-(signR s:ℂ)*((‖F‖^2:ℝ):ℂ))=1:=by
    exact_mod_cast normalizer_sq s F hF
  rw [strip_a_coef,zero_add]
  change (L:ℂ)*(coef p.a 0-(signR s:ℂ)*star F*coef p.b (N:ℤ))=((A/L:ℝ):ℂ)
  rw [←hmul,ha,Complex.ofReal_div]
  apply (eq_div_iff hLn).mpr
  calc
    _ = (A:ℂ)*((L:ℂ)^2*(1-(signR s:ℂ)*(star F*F))):=by ring
    _ = _:=by rw [coeff_star_mul_self,hLs,mul_one]

theorem strip_positive (s:Mode)(p:LoopPair)(N:ℕ)(hp:StripPositive p)
    (hF:Admissible s (stripAmplitude p N)):StripPositive (stripPair s p N) := by
  obtain ⟨A,hA,ha⟩:=hp
  exact ⟨A/normalizer s (stripAmplitude p N),div_pos hA (normalizer_pos _ _ hF),
    strip_const_formula s p N A hA ha hF⟩

lemma strip_support_scalar (p:Laurent)(h:HasSupport p (fun k=>k=0)):p=scalar (coef p 0) := by
  apply laurent_ext
  intro k
  by_cases hk:k=0
  · subst k;simp [scalar]
  · have hz:=coef_zero_of_support h hk
    simp [scalar,Ne.symm hk,hz]

/-- At degree zero the positive-constant determinant gives exactly
one genuine normalized physical transfer. -/
theorem strip_base (s:Mode)(p:LoopPair)(h:StripBand 0 p)(hd:pairDet s p=1)
    (hp:StripPositive p)(hF:Admissible s (stripAmplitude p 0)):
    p=transfer s 0 (stripAmplitude p 0) := by
  obtain ⟨A,hA,ha⟩:=hp
  let B:=coef p.b 0
  let F:=stripAmplitude p 0
  let L:=normalizer s F
  have hap:p.a=scalar (A:ℂ) := by
    have hs:=strip_support_scalar p.a (support_weaken h.1 (fun k hk=>by omega))
    rw [ha] at hs
    exact hs
  have hbp:p.b=scalar B:=strip_support_scalar p.b (support_weaken h.2 (fun k hk=>by omega))
  have he:=eval_pairDet s p (1:ℂ) (by simp) hd
  rw [hap,hbp,eval_scalar,eval_scalar,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hA] at he
  have hF_eq:F=B/(A:ℂ) := by unfold F stripAmplitude;rw [Nat.cast_zero,ha]
  have hfNorm:‖F‖=‖B‖/A := by rw [hF_eq,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hA]
  have hsq:A^2*(1-signR s*‖F‖^2)=1 := by
    rw [hfNorm,div_pow]
    have hdv:A^2≠0:=pow_ne_zero _ hA.ne'
    have hh:A^2*(1-signR s*(‖B‖^2/A^2))=A^2-signR s*‖B‖^2:=by
      field_simp [hdv]
      <;> ring
    rw [hh]
    exact he
  have hAdm:0<1-signR s*‖F‖^2:=hF
  have hL:A=L:= (sq_eq_sq₀ hA.le (normalizer_pos s F hF).le).mp
    (mul_right_cancel₀ hAdm.ne' (hsq.trans (normalizer_sq s F hF).symm))
  apply loop_ext
  · change p.a=scalar (L:ℂ)
    rw [hap,hL]
  · change p.b=mono 0 ((L:ℂ)*F)
    rw [hbp,←hL,hF_eq]
    have hAc:(A:ℂ)≠0:=by exact_mod_cast hA.ne'
    have hB:(A:ℂ)*(B/(A:ℂ))=B:=by rw [mul_comm,div_mul_cancel₀ _ hAc]
    rw [hB]
    rfl

#print axioms strip_det_extreme
#print axioms strip_band_step
#print axioms strip_const_formula
#print axioms strip_base
end BaxterNLFT
end
