module
public import WangFourierDefs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecificLimits.Basic
@[expose] public section
namespace WangRegular
open Filter Set
open scoped Topology
noncomputable section

theorem upper_limit_pair :
    (∀ᶠ m:ℕ in atTop,B_g m<A_g m) ∧
    Tendsto (fun m:ℕ=>((2*m+1:ℕ):ℝ)^2*(B_g m/(A_g m-B_g m))^2)
      atTop (𝓝 (Real.pi^2)) := by
  let g:ℕ→ℝ:=fun m=>((2*m+1:ℕ):ℝ)
  let x:ℕ→ℝ:=fun m=>Real.pi/(2*g m)
  have hg:Tendsto g atTop atTop:=by
    apply tendsto_atTop_mono (fun m=>?_) (tendsto_natCast_atTop_atTop : Tendsto (fun m:ℕ=>(m:ℝ)) atTop atTop)
    dsimp [g];norm_cast;omega
  have hgpos:∀m,0<g m:=by intro m;dsimp [g];positivity
  have hi:Tendsto (fun m=>1/g m) atTop (𝓝 0):=tendsto_const_nhds.div_atTop hg
  have hx0:Tendsto x atTop (𝓝 0):=tendsto_const_nhds.div_atTop (hg.const_mul_atTop (by norm_num : (0:ℝ)<2))
  have hxne:∀m,x m≠0:=by intro m;dsimp [x];positivity
  have hx:Tendsto x atTop (𝓝[≠] 0):=by
    rw [nhdsWithin,tendsto_inf]
    exact ⟨hx0,tendsto_principal.mpr (Filter.Eventually.of_forall hxne)⟩
  have hs:=Real.tendsto_sin_div_nhdsNE_zero.comp hx
  have hmx:Tendsto (fun m:ℕ=>(m:ℝ)*x m) atTop (𝓝 (Real.pi/4)):=by
    have hh:Tendsto (fun m=>(Real.pi/4)*(1-1/g m)) atTop (𝓝 (Real.pi/4)):=by
      have h1:Tendsto (fun _ : ℕ=>(1:ℝ)) atTop (𝓝 1):=tendsto_const_nhds
      have hp:Tendsto (fun _ : ℕ=>Real.pi/4) atTop (𝓝 (Real.pi/4)):=tendsto_const_nhds
      simpa using hp.mul (h1.sub hi)
    refine hh.congr fun m=>?_
    dsimp [x]
    have he:g m=2*(m:ℝ)+1:=by dsimp [g];push_cast;ring
    field_simp [(hgpos m).ne']
    nlinarith only [he]
  have hsin:Tendsto (fun m:ℕ=>Real.sin ((m:ℝ)*x m)^2) atTop (𝓝 ((1:ℝ)/2)):=by
    have H:Real.sin (Real.pi/4)^2=(1:ℝ)/2:=by
      rw [Real.sin_pi_div_four]
      have h:=Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
      nlinarith
    rw [←H]
    exact ((Real.continuous_sin.continuousAt.tendsto).comp hmx).pow 2
  have hDen:Tendsto (fun m=>(Real.sin (x m)/x m)^2*(Real.pi/2)^2)
      atTop (𝓝 ((Real.pi/2)^2)):=by simpa using (hs.pow 2).mul tendsto_const_nhds
  have hA:Tendsto (fun m=>A_g m/(g m)^2) atTop (𝓝 (2/Real.pi^2)):=by
    have H:=hsin.div hDen (by positivity : (Real.pi/2)^2≠0)
    have hval:(1/2:ℝ)/(Real.pi/2)^2=2/Real.pi^2:=by field_simp
    rw [hval] at H
    refine H.congr fun m=>?_
    unfold A_g
    change Real.sin ((m:ℝ)*x m)^2 / ((Real.sin (x m)/x m)^2*(Real.pi/2)^2)=
      (Real.sin ((m:ℝ)*Real.pi/(2*g m))^2/Real.sin (x m)^2)/(g m)^2
    have he:(m:ℝ)*x m=(m:ℝ)*Real.pi/(2*g m):=by dsimp [x];ring
    have hxsin:Real.sin (x m)≠0:=by
      apply ne_of_gt
      apply Real.sin_pos_of_pos_of_lt_pi
      · dsimp [x]; positivity
      · have hg1:1≤g m:=by dsimp [g];norm_cast;omega
        dsimp [x]
        apply (div_lt_iff₀ (by positivity : 0<2*g m)).mpr
        nlinarith only [Real.pi_pos,mul_le_mul_of_nonneg_left hg1 Real.pi_pos.le]
    rw [he]
    field_simp [(hgpos m).ne',hxne m,hxsin,Real.pi_ne_zero]
    dsimp [x]
    field_simp [(hgpos m).ne',Real.pi_ne_zero]
  have hB:Tendsto (fun m=>B_g m/g m) atTop (𝓝 (2/Real.pi)):=by
    have H:Tendsto (fun m=>2/Real.pi+2*Real.pi*(1/g m)) atTop (𝓝 (2/Real.pi)):=by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hi)
    refine H.congr fun m=>?_
    change 2/Real.pi+2*Real.pi*(1/g m)=(2*g m/Real.pi+2*Real.pi)/g m
    field_simp [(hgpos m).ne',Real.pi_ne_zero]
  let D:ℕ→ℝ:=fun m=>A_g m/(g m)^2-(B_g m/g m)*(1/g m)
  have hD:Tendsto D atTop (𝓝 (2/Real.pi^2)):=by
    simpa [D] using hA.sub (hB.mul hi)
  have hDP:∀ᶠ m in atTop,0<D m:=(tendsto_order.mp hD).1 0 (by positivity)
  have hde:∀m,D m=(A_g m-B_g m)/(g m)^2:=by
    intro m
    dsimp [D]
    field_simp [(hgpos m).ne']
  have hAB:∀ᶠ m in atTop,B_g m<A_g m:=by
    filter_upwards [hDP] with m hp
    rw [hde] at hp
    exact sub_pos.mp ((div_pos_iff.mp hp).resolve_right (fun ⟨_,hn⟩=>(not_lt_of_ge (sq_nonneg (g m))) hn) |>.1)
  refine ⟨hAB,?_⟩
  have H:=(hB.div hD (by positivity : (2:ℝ)/Real.pi^2≠0)).pow 2
  have hv:((2/Real.pi)/(2/Real.pi^2))^2=Real.pi^2:=by field_simp [Real.pi_ne_zero]
  rw [hv] at H
  refine H.congr fun m=>?_
  change ((B_g m/g m)/D m)^2=(g m)^2*(B_g m/(A_g m-B_g m))^2
  rw [hde]
  by_cases hh:A_g m-B_g m=0
  · simp [hh]
  · field_simp [(hgpos m).ne',hh]

#print axioms upper_limit_pair
end
end WangRegular
