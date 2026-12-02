module
public import MomentGammaUpper
public import MomentUniformUpper

@[expose] public section
namespace WangMomentSharp
open Real Filter Topology
noncomputable section

theorem gamma_upper_eventually (ε:ℝ)(hε:0<ε):
  ∀ᶠ n:ℕ in atTop,momentGamma n≤(1+ε)*(Real.log (2*(n:ℝ)+1))^2/(2*(n:ℝ)+1)^3 := by
  obtain ⟨K,hK⟩:=eventually_atTop.1 (uniform_feasible_upper ε hε)
  filter_upwards [eventually_ge_atTop (max K 1+1)] with n hn
  let k:=n-1
  have hk:0<k:=by dsimp[k];omega
  have hnEq:n=k+1:=by dsimp[k];omega
  have hkk:K≤k:=by dsimp[k];omega
  have hB:0≤(1+ε)*(Real.log (2*(k:ℝ)+3))^2/(2*(k:ℝ)+3)^3:=by positivity
  have h := source_upper_via_optimizers k hk _ hB (fun N τ y hy=>hK k hkk N τ y hy.1)
  rw [hnEq]
  push_cast
  convert h using 2 <;> ring_nf

#print axioms gamma_upper_eventually
end
end WangMomentSharp
