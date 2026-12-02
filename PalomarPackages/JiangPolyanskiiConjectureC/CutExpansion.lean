module
public import CutLargeProb
public import CutSmallGeneric
public import CutBoundary
@[expose] public section
namespace JiangPolyanskii
open Finset
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option linter.constructorNameAsVariable false
attribute [local irreducible] cutPotential cutSuccess

theorem cut_small_prob {N:ℕ} (b:Bool) (S:Finset (BlockV N)) (hN:0<N) :
    uniformProb (LiftSample N) (fun σ=>900*S.card≤(cutSuccess b S σ).card)
      ≤(2:ℝ)^(2002*S.card)*((S.card:ℝ)/N)^(900*S.card) := by
  classical
  have hp:(0:ℝ)≤(S.card:ℝ)/N:=by positivity
  have h := cut_small_generic (cutPotential b S) (fun σ:LiftSample N=>cutHit S σ)
    (900*S.card) ((S.card:ℝ)/N) hp (by
      intro J _
      apply (cut_joint S J hN).trans
      rw [←Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun q _=>cutP_nonneg S q) (fun q _=>cutP_le_size S q))
  have hevent : (fun σ:LiftSample N=>900*S.card≤(cutSuccess b S σ).card) =
    (fun σ:LiftSample N=>900*S.card≤((cutPotential b S).filter (cutHit S σ)).card) := by
      funext σ;unfold cutSuccess;rfl
  rw [hevent]
  exact h.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (cutPotential_card b S)) (pow_nonneg hp _))

theorem block_expansion_failure_bound (N:ℕ) (hN:0<N) (b:Bool) :
    uniformProb (LiftSample N) (fun σ=>¬Expands (blockGraph σ b) 200)≤1/8 := by
  classical
  let bad (S:Finset (BlockV N)) (σ:LiftSample N) := 900*S.card≤(cutSuccess b S σ).card
  have h := cut_union_bound N hN bad
    (fun S _ _ _=>cut_small_prob b S hN)
    (fun S _ hs _=>cut_large_prob b S hN hs)
  apply le_trans (uniformProb_mono _ _ ?_) h
  intro σ hσ
  unfold Expands at hσ
  push Not at hσ
  obtain ⟨S,hc,hb⟩:=hσ
  have hc':2*S.card≤2002*N := by simpa [BlockV,Fintype.card_prod] using hc
  have hS:0<S.card := by
    by_contra hn
    have hz:S.card=0:=by omega
    rw [hz,Nat.cast_zero,mul_zero] at hb
    have hnon:0≤directedBoundary (blockGraph σ b) S:=by
      unfold directedBoundary
      apply Finset.sum_nonneg
      intro x _
      apply Finset.sum_nonneg
      intro y _
      split <;> norm_num
    linarith
  exact ⟨S,hS,hc',cut_boundary_fail b S σ hb⟩

theorem lift_expansion_failure_bound (N:ℕ) (hN:0<N) :
    uniformProb (LiftSample N) (fun σ=>∃b:Bool,¬Expands (blockGraph σ b) 200)≤1/2 := by
  have h := uniformProb_union (fun b:Bool=>fun σ:LiftSample N=>¬Expands (blockGraph σ b) 200)
  rw [Fintype.sum_bool] at h
  have h0 := block_expansion_failure_bound N hN false
  have h1 := block_expansion_failure_bound N hN true
  linarith

#print axioms lift_expansion_failure_bound
end
end JiangPolyanskii
