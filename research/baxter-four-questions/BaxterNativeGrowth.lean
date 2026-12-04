module
public import BaxterSpectralGrowth
public import NLFTLayerStrip
public import NLFTNativeSequence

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

/-- Both physical determinant signs have arbitrarily large actual
native l¹ norm at *each fixed* Wiener norm B>1 of the off-diagonal.
The finite potential is defined on all integer sites, is precisely zero
outside its contiguous native interval, and satisfies every local
admissibility restriction. -/
theorem large_native_inverse (s:Mode)(B R:ℝ)(hB:1<B):
    ∃ N:ℕ,∃ F:ℤ→ℂ,∃ p:LoopPair,
      (∀k,Admissible s (F k)) ∧
      (∀k,(k<0∨(N:ℤ)<k)→F k=0) ∧
      block s F 0 (N+1)=p ∧ pairDet s p=1 ∧
      FiniteOuter p.a ∧ StripAntiInverse p ∧
      Wnorm p.b=B ∧ R<blockMass F 0 (N+1) ∧
      CircleBound p.b (1/2) := by
  obtain ⟨N,p,hp,hd,hPos,hInv,hOuter,hBnorm,hLarge,hA,hb⟩:=
    large_spectral_pair s B (2*Real.exp R) (1/2) hB (by norm_num)
  obtain ⟨F,hF,hFs,hEq⟩:=finite_layer_strip_block s p N hp hd hPos (fun _=>hInv)
  let A:=normalizerProduct s F 0 (N+1)
  have hA0:0<A:=(normalizerProduct_pos s F 0 (N+1) hF)
  have hAconst:coef p.a 0=(A:ℂ):=by
    rw [←hEq]
    exact block_a_const s F 0 (N+1)
  have hAclose:=coef_le_circle (p.a-1) (1/2) hA 0
  rw [coef_sub,coef_one,ite_eq_left rfl,hAconst,show (1:ℂ)=((1:ℝ):ℂ) by norm_num,
    ←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hAclose
  have hAupper:A≤2:=by linarith [(abs_le.mp hAclose).2]
  have hMass:R<blockMass F 0 (N+1):=by
    by_contra! hR
    have hbound:=block_norm_le s F 0 (N+1) hF
    rw [hEq] at hbound
    change pairNorm p≤A*Real.exp (blockMass F 0 (N+1)) at hbound
    have hbound':pairNorm p≤2*Real.exp R:=
      hbound.trans (mul_le_mul hAupper (Real.exp_le_exp.mpr hR) (Real.exp_pos _).le (by norm_num))
    change Wnorm p.a+Wnorm p.b≤_ at hbound'
    linarith [Wnorm_nonneg p.b]
  exact ⟨N,F,p,hF,hFs,hEq,hd,hOuter,hInv,hBnorm,hMass,hb⟩

/-- Literal finite-sequence statement for the split SU(1,1) transform.
The counterexamples satisfy the true unit-disk restriction on every
native amplitude and have actual normalized exterior analytic a. -/
theorem question1_fixed_norm_failure (B R:ℝ)(hB:1<B):
    ∃ F:Laurent,∃ p:LoopPair,ActualFiniteNLFT .split F p ∧
      Summable (fun k:ℤ=>‖coef F k‖^2) ∧
      Wnorm p.b=B ∧ R<(∑' k:ℤ,‖coef F k‖) ∧ FiniteOuter p.a := by
  obtain ⟨N,f,p,hf,hfs,hEq,hd,ha,hInv,hb,hMass,hC⟩:=large_native_inverse .split B R hB
  let L:=intervalList f 0 (N+1)
  have ho:OrderedL L:=ordered_interval _ _ _
  have hAd:∀x∈L,Admissible .split x.2:=by
    intro x hx
    have h:=mem_interval f 0 (N+1) x hx
    rw [h.2.2]
    exact hf _
  have he:p=finiteProduct .split L:=hEq.symm
  refine ⟨nativePotential L,p,⟨L,native_represents L ho,hAd,he⟩,
    finite_l2_actual _,hb,?_,ha⟩
  rw [finite_l1_actual,nativePotential_mass L ho]
  simpa only [L,listMass_interval] using hMass

/-- Exact negative answer to the literal split inverse-norm question.
Already the finite subclass violates every constant. -/
theorem question1_literal_false :
    ¬∃ C:ℝ,∀ F:Laurent,∀ p:LoopPair,ActualFiniteNLFT .split F p→
      (∑' k:ℤ,‖coef F k‖)≤C*Wnorm p.b := by
  rintro ⟨C,hC⟩
  obtain ⟨F,p,hF,_,hb,hm,_⟩:=question1_fixed_norm_failure 2 (2*|C|+1) (by norm_num)
  have h:=hC F p hF
  rw [hb] at h
  linarith [le_abs_self C]

#print axioms large_native_inverse
#print axioms question1_fixed_norm_failure
#print axioms question1_literal_false
end BaxterNLFT
end

