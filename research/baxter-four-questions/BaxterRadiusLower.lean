module
public import NLFTMeanOuter

@[expose] public section
noncomputable section
namespace BaxterNLFT
open scoped BigOperators
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false

/-- Literal radius property of Question 3: the constant depends on
the gap η, never on the native potential, its support, or the degree. -/
def BaxterRadius (τ:ℝ):Prop :=
  ∀ η:ℝ,0<η→∃ C:ℝ,∀ F a:FourierL2,∀ b:Wiener,
    ActualCompactNLFT F a (wToL2 b)→NormalizedMeanOuter a b→‖b‖<τ-η→
      Summable (fun n:ℤ=>‖F n‖) ∧ (∑' n:ℤ,‖F n‖)≤C

theorem baxter_radius_one:BaxterRadius 1 := by
  intro η hη
  refine ⟨1/η^2,?_⟩
  intro F a b h hO hb
  have hB:‖b‖<1:=by linarith
  obtain ⟨hs,hbound⟩:=compact_inverse_mean_outer F a b hB h hO
  refine ⟨hs,hbound.trans ?_⟩
  let t:ℝ:=1-‖b‖^2
  have ht:η≤t:=by
    unfold t
    have h0:=norm_nonneg b
    nlinarith [mul_nonneg h0 (sub_nonneg.mpr hB.le)]
  have ht0:0<t:=hη.trans_le ht
  have ht1:t≤1:=by unfold t;linarith [sq_nonneg ‖b‖]
  have hsqrt:t≤Real.sqrt t:=by
    apply (sq_le_sq₀ ht0.le (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt ht0.le]
    nlinarith [mul_nonneg ht0.le (sub_nonneg.mpr ht1)]
  have hden:0<t*Real.sqrt t:=mul_pos ht0 (Real.sqrt_pos.mpr ht0)
  have hη2:0<η^2:=by positivity
  change ‖b‖/(t*Real.sqrt t)≤1/η^2
  apply (div_le_div_iff₀ hden hη2).mpr
  calc
    _ ≤ 1*η^2:=mul_le_mul_of_nonneg_right hB.le hη2.le
    _ ≤ 1*(t*Real.sqrt t):=by
      rw [one_mul,one_mul]
      have h1:=mul_le_mul ht ht (by positivity : 0≤η) ht0.le
      have h2:=mul_le_mul_of_nonneg_left hsqrt ht0.le
      rw [←pow_two] at h1
      exact h1.trans h2

#print axioms baxter_radius_one
end BaxterNLFT
end

