module
public import MomentGammaUpperAsymptotic
public import MomentGammaLower

@[expose] public section
namespace WangMomentSharp
open Filter Topology Real
noncomputable section

theorem gamma_limit_of_lower (hLower:∀ε:ℝ,0<ε→∀ᶠ n:ℕ in atTop,
    (1-ε)*(Real.log (2*(n:ℝ)+1))^2/(2*(n:ℝ)+1)^3≤momentGamma n) :
    Tendsto (fun n:ℕ=>momentGamma n*(2*(n:ℝ)+1)^3/(Real.log (2*(n:ℝ)+1))^2) atTop (𝓝 1):=by
  apply tendsto_order.2
  constructor
  · intro a ha
    let ε:ℝ:=(1-a)/2
    have hε:0<ε:=by dsimp[ε];linarith
    filter_upwards [hLower ε hε,eventually_gt_atTop (0:ℕ)] with n hn hn0
    have hnR:0<(n:ℝ):=by exact_mod_cast hn0
    have hlog:0<Real.log (2*(n:ℝ)+1):=Real.log_pos (by linarith)
    have hh:(1-ε)≤momentGamma n*(2*(n:ℝ)+1)^3/(Real.log (2*(n:ℝ)+1))^2:=by
      apply (le_div_iff₀ (sq_pos_of_pos hlog)).2
      exact (div_le_iff₀ (by positivity : 0<(2*(n:ℝ)+1)^3)).1 hn
    exact (show a<1-ε by dsimp[ε];linarith).trans_le hh
  · intro a ha
    let ε:ℝ:=(a-1)/2
    have hε:0<ε:=by dsimp[ε];linarith
    filter_upwards [gamma_upper_eventually ε hε,eventually_gt_atTop (0:ℕ)] with n hn hn0
    have hnR:0<(n:ℝ):=by exact_mod_cast hn0
    have hlog:0<Real.log (2*(n:ℝ)+1):=Real.log_pos (by linarith)
    have hh:momentGamma n*(2*(n:ℝ)+1)^3/(Real.log (2*(n:ℝ)+1))^2≤1+ε:=by
      apply (div_le_iff₀ (sq_pos_of_pos hlog)).2
      convert (le_div_iff₀ (by positivity : 0<(2*(n:ℝ)+1)^3)).1 hn using 1
    exact hh.trans_lt (show 1+ε<a by dsimp[ε];linarith)
#print axioms gamma_limit_of_lower
end
end WangMomentSharp
