module
public import CutMass
public import CutMGF
public import CutUnion
@[expose] public section
namespace JiangPolyanskii
open Finset
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option exponentiation.threshold 4096
set_option linter.constructorNameAsVariable false
attribute [local irreducible] cutPotential cutSuccess

theorem cut_large_prob {N:ℕ} (b:Bool) (S:Finset (BlockV N)) (hN:0<N)
    (hhalf:2*S.card≤2002*N) :
    uniformProb (LiftSample N) (fun σ=>900*S.card≤(cutSuccess b S σ).card)
      ≤(1/2:ℝ)^(65*S.card) := by
  classical
  have hm := mgf_tail (cutPotential b S) (fun σ:LiftSample N=>cutHit S σ)
    (cutP S) (900*S.card) (fun J _=>cut_joint S J hN)
  have hex : ∏q∈cutPotential b S,(1+cutP S q) ≤ Real.exp (501*(S.card:ℝ)) := by
    calc
      _ ≤ ∏q∈cutPotential b S,Real.exp (cutP S q) := by
        apply Finset.prod_le_prod₀
        · intro q _; linarith [cutP_nonneg S q]
        · intro q _; linarith [Real.add_one_le_exp (cutP S q)]
      _ = Real.exp (∑q∈cutPotential b S,cutP S q) := (Real.exp_sum _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (cut_mass_le b S hN hhalf)
  have hExp : Real.exp (501*(S.card:ℝ)) ≤ (3:ℝ)^(501*S.card) := by
    have he : 501*(S.card:ℝ) = ((501*S.card:ℕ):ℝ)*1 := by push_cast; ring
    rw [he,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_nonneg _) cut_exp_one _
  have h2 : (3:ℝ)^(501*S.card) ≤ (2:ℝ)^(835*S.card) := by
    rw [pow_mul,pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    norm_num
  have hratio : (2:ℝ)^(835*S.card)/(2:ℝ)^(900*S.card)=(1/2:ℝ)^(65*S.card) := by
    rw [pow_mul,pow_mul,←div_pow,pow_mul]
    congr 1
    norm_num
  have hevent : (fun σ:LiftSample N=>900*S.card≤(cutSuccess b S σ).card) =
    (fun σ:LiftSample N=>900*S.card≤((cutPotential b S).filter (cutHit S σ)).card) := by
      funext σ
      unfold cutSuccess
      rfl
  rw [hevent]
  calc
    _ ≤ (∏q∈cutPotential b S,(1+cutP S q))/(2:ℝ)^(900*S.card) := hm
    _ ≤ (2:ℝ)^(835*S.card)/(2:ℝ)^(900*S.card) :=
      div_le_div_of_nonneg_right (hex.trans (hExp.trans h2)) (by positivity)
    _ = _ := hratio

#print axioms cut_large_prob
end
end JiangPolyanskii
