module
public import MomentGammaLimit
public import MomentLowerRootExists
public import MomentLowerCountParams

@[expose] public section
namespace WangMomentSharp
open Filter Topology Real
noncomputable section

theorem wang_abstract_sharp_limit :
    Tendsto (fun n:ℕ=>momentGamma n*(2*(n:ℝ)+1)^3/(Real.log (2*(n:ℝ)+1))^2) atTop (𝓝 1):=by
  apply gamma_limit_of_lower
  have h := lower_roots_eventually 79 (by
    filter_upwards [lower_count_eventually] with n hn S hSn hS horth
    exact hn S hS hSn horth)
  exact gamma_lower_of_good_roots 79 (by norm_num) h

#print axioms wang_abstract_sharp_limit
end
end WangMomentSharp
