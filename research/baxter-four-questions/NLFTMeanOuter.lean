module
public import NLFTSubcritical

@[expose] public section
noncomputable section
namespace BaxterNLFT
open scoped BigOperators Topology
open Filter UniformSpace
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false

/-- Actual completed Parseval constant, by extension of the finite
polynomial identity on the genuinely dense Laurent subalgebra. -/
lemma norm2W_square_coef (x:Wiener):
    wcoef (x*wreflect x) 0=((norm2W x^2:ℝ):ℂ) := by
  refine UniformSpace.Completion.induction_on x ?_ ?_
  · exact isClosed_eq ((wcoef_cont 0).comp (continuous_id.mul wreflect_cont))
      (Complex.continuous_ofReal.comp (norm2W_cont.pow 2))
  · intro p
    change wcoef (wEmb p*wreflect (wEmb p)) 0=((norm2W (wEmb p)^2:ℝ):ℂ)
    rw [wreflect_emb,←map_mul,wcoef_emb,coef_norm_square,norm2W_emb,l2Emb_norm_sq]

lemma norm2W_one_sq:norm2W (1:Wiener)^2=1 := by
  have h:=norm2W_square_coef (1:Wiener)
  rw [wreflect_one,mul_one,wcoef_one,ite_eq_left rfl] at h
  exact_mod_cast h.symm

lemma norm2W_sub_one_sq (x:Wiener):
    norm2W (x-1)^2=norm2W x^2+1-2*(wcoef x 0).re := by
  have h:=norm2W_square_coef (x-1)
  rw [wreflect_sub,wreflect_one] at h
  rw [show (x-1)*(wreflect x-1)=x*wreflect x-x-wreflect x+1 by ring] at h
  rw [wcoef_add,wcoef_sub,wcoef_sub,norm2W_square_coef,wcoef_reflect,neg_zero,wcoef_one,ite_eq_left rfl] at h
  have hr:=congrArg Complex.re h
  simp only [Complex.add_re,Complex.sub_re,Complex.ofReal_re,Complex.star_def,Complex.conj_re,Complex.one_re] at hr
  linarith

/-- Exact L² energy ledger after multiplication by any actual Wiener
function, derived solely from the physical compact determinant. -/
lemma norm2W_scaled_ledger (a b v:Wiener)
    (hd:a*wreflect a+b*wreflect b=1):
    norm2W (a*v)^2+norm2W (b*v)^2=norm2W v^2 := by
  have h:(a*v)*wreflect (a*v)+(b*v)*wreflect (b*v)=v*wreflect v:=by
    rw [wreflect_mul,wreflect_mul]
    calc
      _ =(a*wreflect a+b*wreflect b)*(v*wreflect v):=by ring
      _ = _:=by rw [hd,one_mul]
  have hc:=congrArg (fun x:Wiener=>wcoef x 0) h
  rw [wcoef_add,norm2W_square_coef,norm2W_square_coef,norm2W_square_coef] at hc
  exact_mod_cast hc

lemma bilateral_scaled_ledger (F:FourierL2)(J:ℕ)(v:Wiener):
    norm2W (wEmb (bilateralPair F J).a*v)^2+
      norm2W (wEmb (bilateralPair F J).b*v)^2=norm2W v^2 := by
  apply norm2W_scaled_ledger
  have h:=bilateral_det F J
  have h':(bilateralPair F J).a*reflect (bilateralPair F J).a+
      (bilateralPair F J).b*reflect (bilateralPair F J).b=1:=by
    simpa [pairDet,signL,sub_neg_eq_add,neg_mul] using h
  rw [wreflect_emb,wreflect_emb,←map_mul,←map_mul,←map_add,h',map_one]

lemma canonical_scaled_ledger (b:Wiener)(hb:‖b‖<1):
    1+norm2W (b*canonicalInverse b)^2=norm2W (canonicalInverse b)^2 := by
  have hd:canonicalOuter b*wreflect (canonicalOuter b)+b*wreflect b=1:=by
    rw [canonical_det b hb,sub_add_cancel]
  have h:=norm2W_scaled_ledger (canonicalOuter b) b (canonicalInverse b) hd
  rwa [canonical_inverse,norm2W_one_sq] at h

lemma wToL2_mul_tendsto (u:ℕ→Wiener)(x v:Wiener)
    (h:Tendsto (fun j=>wToL2 (u j)) atTop (𝓝 (wToL2 x))):
    Tendsto (fun j=>wToL2 (u j*v)) atTop (𝓝 (wToL2 (x*v))) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h0:=tendsto_iff_norm_sub_tendsto_zero.mp h
  have hB:Tendsto (fun j:ℕ=>‖v‖*‖wToL2 (u j)-wToL2 x‖) atTop (𝓝 0) := by
    simpa using h0.const_mul ‖v‖
  apply squeeze_zero (fun _=>norm_nonneg _) (fun j=>?_ ) hB
  rw [←map_sub,←map_sub,←sub_mul]
  change norm2W ((u j-x)*v)≤‖v‖*norm2W (u j-x)
  rw [mul_comm]
  exact norm2W_mul_le _ _

/-- The standard normalized outer mean-log equality, with the boundary
log expressed by its proven absolutely convergent Fourier series.
For compact determinant, log|a|=(1/2)log(1-|b|²), so this is exactly
a(infinity)=exp(mean log|a|), not a stronger R-H premise. -/
def NormalizedMeanOuter (a:FourierL2)(b:Wiener):Prop :=
  a 0=(outerA0 b:ℂ)

/-- In the actual bilateral model, normalized mean-log outerness implies
the canonical analytic factor, by an exact scaled L² norm argument.
In particular no Wiener regularity of a is assumed in this bridge. -/
theorem mean_outer_is_canonical (F a:FourierL2)(b:Wiener)(hb:‖b‖<1)
    (h:ActualCompactNLFT F a (wToL2 b))(ho:NormalizedMeanOuter a b):
    CanonicalOuterCompactNLFT F b := by
  let A:ℕ→Wiener:=fun J=>wEmb (bilateralPair F J).a
  let B:ℕ→Wiener:=fun J=>wEmb (bilateralPair F J).b
  let v:=canonicalInverse b
  let q:ℕ→Wiener:=fun J=>A J*v
  have hB:Tendsto (fun j=>wToL2 (B j)) atTop (𝓝 (wToL2 b)):=by simpa [B] using h.2
  have hMul:=wToL2_mul_tendsto B b v hB
  have ht:Tendsto (fun J=>norm2W (B J*v)^2) atTop (𝓝 (norm2W (b*v)^2)):=
    hMul.norm.pow 2
  have hLedger(J:ℕ):norm2W (q J)^2+norm2W (B J*v)^2=norm2W v^2:=
    bilateral_scaled_ledger F J v
  have hQ: (fun J:ℕ=>norm2W (q J)^2)=(fun J=>norm2W v^2-norm2W (B J*v)^2):=by
    funext J
    linarith [hLedger J]
  have hLimQ:Tendsto (fun J:ℕ=>norm2W (q J)^2) atTop (𝓝 1) := by
    rw [hQ]
    have ht' := (tendsto_const_nhds (x:=norm2W v^2)).sub ht
    have h0:norm2W v^2-norm2W (b*v)^2=1:=by
      have hh:=canonical_scaled_ledger b hb
      dsimp [v]
      linarith
    rwa [h0] at ht'
  have hA0:Tendsto (fun J:ℕ=>wcoef (A J) 0) atTop (𝓝 (outerA0 b:ℂ)):=by
    have H:=l2_eval_tendsto h.1 0
    rw [show a 0=(outerA0 b:ℂ) from ho] at H
    simpa [A,l2Emb_apply] using H
  have hqcoef (J:ℕ):wcoef (q J) 0=wcoef (A J) 0*wcoef v 0:=by
    apply wcoef_mul_zero_nonpos
    · apply (wSupport_emb _ _).mpr
      exact block_a_nonpos .compact (fun k=>F k) _ _
    · exact canonicalInverse_support b
  have hqLim:Tendsto (fun J=>wcoef (q J) 0) atTop (𝓝 1):=by
    have H:=hA0.mul_const (wcoef v 0)
    have hV:wcoef v 0=(1/(outerA0 b):ℂ):=canonicalInverse_const b hb
    have hC:(outerA0 b:ℂ)*wcoef v 0=1:=by
      rw [hV]
      field_simp [show (outerA0 b:ℂ)≠0 by exact_mod_cast (outerA0_pos b).ne']
    rw [hC] at H
    simpa only [hqcoef] using H
  have hRe:Tendsto (fun J=> (wcoef (q J) 0).re) atTop (𝓝 1):=by
    have H:=(Complex.continuous_re.tendsto (1:ℂ)).comp hqLim
    change Tendsto (fun J=> (wcoef (q J) 0).re) atTop (𝓝 ((1:ℂ).re)) at H
    simpa only [Complex.one_re] using H
  have hQerror:Tendsto (fun J=>norm2W (q J-1)^2) atTop (𝓝 0):=by
    have hh: (fun J:ℕ=>norm2W (q J-1)^2)=
        (fun J=>norm2W (q J)^2+1-2*(wcoef (q J) 0).re):=funext (fun J=>norm2W_sub_one_sq _)
    rw [hh]
    have HH:=(hLimQ.add_const 1).sub (hRe.const_mul 2)
    norm_num at HH ⊢
    exact HH
  have hQerror':Tendsto (fun J=>norm2W (q J-1)) atTop (𝓝 0):=by
    have H:=(Real.continuous_sqrt.tendsto (0:ℝ)).comp hQerror
    change Tendsto (fun J=>Real.sqrt (norm2W (q J-1)^2)) atTop (𝓝 (Real.sqrt 0)) at H
    simpa only [Real.sqrt_zero,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm2W_nonneg _)] using H
  have hAc:Tendsto (fun J=>wToL2 (A J)) atTop (𝓝 (wToL2 (canonicalOuter b))):=by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hS:Tendsto (fun J:ℕ=>‖canonicalOuter b‖*norm2W (q J-1)) atTop (𝓝 0):=by
      simpa using hQerror'.const_mul ‖canonicalOuter b‖
    apply squeeze_zero (fun _=>norm_nonneg _) (fun J=>?_) hS
    rw [←map_sub]
    change norm2W (A J-canonicalOuter b)≤_
    have he:A J-canonicalOuter b=canonicalOuter b*(q J-1):=by
      unfold q v
      rw [mul_sub,mul_one,←mul_assoc,mul_comm (canonicalOuter b) (A J),mul_assoc,canonical_inverse,mul_one]
    rw [he]
    exact norm2W_mul_le _ _
  have hAc':Tendsto (fun J=>l2Emb (bilateralPair F J).a) atTop
      (𝓝 (wToL2 (canonicalOuter b))):=by simpa [A] using hAc
  exact ⟨hAc',h.2⟩

/-- Full source outerness version: a is the actual l² transform and only its
normalized mean-log equality is required. -/
theorem compact_inverse_mean_outer (F a:FourierL2)(b:Wiener)(hb:‖b‖<1)
    (h:ActualCompactNLFT F a (wToL2 b))(ho:NormalizedMeanOuter a b):
    Summable (fun n:ℤ=>‖F n‖) ∧
      (∑' n:ℤ,‖F n‖)≤‖b‖/((1-‖b‖^2)*Real.sqrt (1-‖b‖^2)) :=
  compact_inverse_subcritical F b hb (mean_outer_is_canonical F a b hb h ho)

#print axioms norm2W_square_coef
#print axioms mean_outer_is_canonical
#print axioms compact_inverse_mean_outer
end BaxterNLFT
end

