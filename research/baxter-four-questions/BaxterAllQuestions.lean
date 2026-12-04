module
public import BaxterNativeGrowth
public import BaxterRadiusLower
public import NLFTFiniteBilateral
public import NLFTFiniteCanonical
public import BaxterFiniteSequence

@[expose] public section
noncomputable section
namespace BaxterNLFT
open scoped BigOperators
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false

/-- Every fixed supercritical Wiener sphere has actual native compact
counterexamples in precisely the same outer model as the positive
subcritical theorem, not merely arbitrary determinant pairs. -/
theorem compact_fixed_norm_failure (B R:ℝ)(hB:1<B):
    ∃ F a:FourierL2,∃ b:Wiener,
      ActualCompactNLFT F a (wToL2 b) ∧ NormalizedMeanOuter a b ∧
      ‖b‖=B ∧ Summable (fun n:ℤ=>‖F n‖) ∧ R<(∑' n:ℤ,‖F n‖) := by
  obtain ⟨N,f,p,hf,hfs,hEq,hd,ha,hInv,hb,hMass,hC⟩:=large_native_inverse .compact B R hB
  let F:=l2Emb (nativeFinite f N)
  let b:=wEmb p.b
  let a:=l2Emb p.a
  obtain ⟨v,hv,hvs⟩:=hInv
  have hCan:=finite_pair_canonical p (1/2) hC (by norm_num) ha hd v hv hvs
  have hAct:ActualCompactNLFT F a (wToL2 b):=by
    dsimp [b,a,F]
    rw [wToL2_emb]
    exact nativeFinite_actual_compact f N hfs p hEq
  have hOut:NormalizedMeanOuter a b:=by
    change l2Emb p.a 0=(outerA0 (wEmb p.b):ℂ)
    rw [l2Emb_apply,←wcoef_emb p.a 0,hCan,canonical_const_finite p.b (1/2) hC (by norm_num)]
  have hBn:‖b‖=B:=by dsimp [b];rw [norm_wEmb,hb]
  have hS:Summable (fun n:ℤ=>‖F n‖):=by
    dsimp [F]
    apply summable_of_ne_finset_zero (s:=supp (nativeFinite f N))
    intro n hn
    rw [coef_eq_zero_of_notMem hn,norm_zero]
  have hM:R<(∑' n:ℤ,‖F n‖):=by
    dsimp [F]
    rw [finite_l1_actual,nativeFinite_mass]
    exact hMass
  exact ⟨F,a,b,hAct,hOut,hBn,hS,hM⟩

theorem baxter_radius_upper (τ:ℝ)(hτ:BaxterRadius τ):τ≤1 := by
  by_contra! H
  let η:ℝ:=(τ-1)/4
  let B:ℝ:=(τ+1)/2
  have hη:0<η:=by dsimp [η];linarith
  have hB:1<B:=by dsimp [B];linarith
  have hSmall:B<τ-η:=by dsimp [B,η];linarith
  obtain ⟨C,hC⟩:=hτ η hη
  obtain ⟨F,a,b,hA,hO,hBN,hS,hM⟩:=compact_fixed_norm_failure B (C+1) hB
  have h:=hC F a b hA hO (by rwa [hBN])
  linarith [h.2]

/-- The exact answer to source Question 3, with its universal gap
quantifier and arbitrary square-summable actual two-sided potentials. -/
theorem question3_sharp_radius:BaxterRadius 1 ∧ ∀ τ:ℝ,BaxterRadius τ→τ≤1 :=
  ⟨baxter_radius_one,baxter_radius_upper⟩

/-- Grouped exact answers to all four numbered questions of
Alexis–Mnatsakanyan–Oganesyan arXiv:2610.01711v1. -/
theorem all_four_baxter_questions :
    (¬∃ C:ℝ,∀ F:Laurent,∀ p:LoopPair,ActualFiniteNLFT .split F p→
      (∑' k:ℤ,‖coef F k‖)≤C*Wnorm p.b) ∧
    (¬∃ C:ℝ,∀ F:Laurent,∀ p:LoopPair,ActualFiniteNLFT .compact F p→
      FiniteOuter p.a→(∑' k:ℤ,‖coef F k‖)≤C*(Wnorm p.a+Wnorm p.b)) ∧
    (BaxterRadius 1 ∧ ∀ τ:ℝ,BaxterRadius τ→τ≤1) ∧
    (∀ cap:ℝ,0<cap→¬∃ C:ℝ,∀ F:Laurent,∀ p:LoopPair,ActualFiniteNLFT .compact F p→
      (∀ k:ℤ,‖coef F k‖<cap)→FiniteOuter p.a→(∑' k:ℤ,‖coef F k‖)≤C*Wnorm p.b) :=
  ⟨question1_literal_false,question2_literal_false,question3_sharp_radius,question4_literal_false⟩

#print axioms compact_fixed_norm_failure
#print axioms question3_sharp_radius
#print axioms all_four_baxter_questions
end BaxterNLFT
end

