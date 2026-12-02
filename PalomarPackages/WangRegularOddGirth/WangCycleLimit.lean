module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecificLimits.Basic
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology
namespace WangRegular
theorem cycle_scaled_limit :
    Tendsto (fun m:ℕ=>((2*m+1:ℕ):ℝ)^2*(2-2*Real.cos (Real.pi/(2*m+1:ℕ))))
      atTop (𝓝 (Real.pi^2)) := by
  let g:ℕ→ℝ:=fun m=>((2*m+1:ℕ):ℝ)
  let x:ℕ→ℝ:=fun m=>Real.pi/(2*g m)
  have hg:Tendsto g atTop atTop:=by
    apply tendsto_atTop_mono (fun m=>?_ ) (tendsto_natCast_atTop_atTop : Tendsto (fun m:ℕ=>(m:ℝ)) atTop atTop)
    dsimp [g];norm_cast;omega
  have hx0:Tendsto x atTop (𝓝 0):=by
    exact tendsto_const_nhds.div_atTop (hg.const_mul_atTop (by norm_num : (0:ℝ)<2))
  have hxne:∀ m:ℕ,x m≠0:=by intro m;dsimp [x,g];positivity
  have hx:Tendsto x atTop (𝓝[≠] 0) := by
    rw [nhdsWithin,tendsto_inf]
    exact ⟨hx0,tendsto_principal.mpr (Filter.Eventually.of_forall hxne)⟩
  have hs:=Real.tendsto_sin_div_nhdsNE_zero.comp hx
  have hl : Tendsto (fun m=>Real.pi^2*(Real.sin (x m)/x m)^2) atTop (𝓝 (Real.pi^2)) := by
    simpa using tendsto_const_nhds.mul (hs.pow 2)
  refine hl.congr (fun m=>?_)
  have hgd : g m≠0 := by dsimp [g];positivity
  have hangle : Real.pi/g m=2*x m := by dsimp [x]; ring
  change Real.pi^2*(Real.sin (x m)/x m)^2=g m^2*(2-2*Real.cos (Real.pi/g m))
  rw [hangle,Real.cos_two_mul_eq_one_sub]
  dsimp [x]
  field_simp [hgd,Real.pi_ne_zero]
  ring

#print axioms cycle_scaled_limit
end WangRegular
