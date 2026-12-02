module
public import MomentSourceCheb
public import Mathlib.Analysis.SpecialFunctions.Arcosh

@[expose] public section
open Real Set Finset
namespace WangMomentSharp

theorem sinh_le_t_cosh (u t:ℝ)(ht:0≤t)(htu:t≤u) :
    Real.sinh t≤t*Real.cosh u:=by
  let f:=fun x:ℝ=>x*Real.cosh u-Real.sinh x
  have hf (x:ℝ):HasDerivAt f (Real.cosh u-Real.cosh x) x:=by
    simpa [f, Pi.sub_def] using ((hasDerivAt_id x).mul_const (Real.cosh u)).sub (Real.hasDerivAt_sinh x)
  have hm:MonotoneOn f (Set.Icc 0 u):=by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact (continuous_iff_continuousAt.mpr (fun x=>(hf x).continuousAt)).continuousOn
    · exact (show Differentiable ℝ f from fun x=>(hf x).differentiableAt).differentiableOn
    · intro x hx
      rw [(hf x).deriv]
      have hx':x∈Set.Icc 0 u:=interior_subset hx
      apply sub_nonneg.mpr
      exact Real.cosh_le_cosh.2 (by rw [abs_of_nonneg hx'.1,abs_of_nonneg (ht.trans htu)];exact hx'.2)
  have h:=hm (show (0:ℝ)∈Set.Icc 0 u from ⟨le_rfl,ht.trans htu⟩) (show t∈Set.Icc 0 u from ⟨ht,htu⟩) ht
  simpa [f] using (sub_nonneg.mp (by simpa [f] using h:0≤f t))

theorem one_sub_inv_cosh (u:ℝ)(hu:0≤u):
    1-(Real.cosh u)⁻¹≤u^2/2:=by
  let f:=fun x:ℝ=>x^2/2*Real.cosh u-(Real.cosh x-1)
  have hf (x:ℝ):HasDerivAt f (x*Real.cosh u-Real.sinh x) x:=by
    have hh:=(((hasDerivAt_id x).pow 2).div_const 2).mul_const (Real.cosh u)
    convert hh.sub ((Real.hasDerivAt_cosh x).sub_const 1) using 1 <;> simp[f, Pi.sub_def]
  have hm:MonotoneOn f (Set.Icc 0 u):=by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact (continuous_iff_continuousAt.mpr (fun x=>(hf x).continuousAt)).continuousOn
    · exact (show Differentiable ℝ f from fun x=>(hf x).differentiableAt).differentiableOn
    · intro x hx
      rw [(hf x).deriv]
      have hx':x∈Set.Icc 0 u:=interior_subset hx
      exact sub_nonneg.mpr (sinh_le_t_cosh u x hx'.1 hx'.2)
  have h:=hm (show (0:ℝ)∈Set.Icc 0 u from ⟨le_rfl,hu⟩) (show u∈Set.Icc 0 u from ⟨hu,le_rfl⟩) hu
  have h' : Real.cosh u-1≤u^2/2*Real.cosh u:=by simpa [f] using (sub_nonneg.mp (by simpa [f] using h:0≤f u))
  rw [show 1-(Real.cosh u)⁻¹=(Real.cosh u-1)/(Real.cosh u) by field_simp]
  exact (div_le_iff₀ (Real.cosh_pos u)).2 h'


theorem source_top_bound {I:Type*}[Fintype I][DecidableEq I]
    (v:I→ℝ)(i0:I)(k:ℕ)(hk:1≤k)(ha:1≤v i0)
    (hrest:∀i≠i0,|v i|≤1)
    (hm:∀ j,1≤j→j≤k→∑ i,(v i)^(2*j+1)=0) :
    let Q:=∑ i,(v i)^2
    let a:=v i0
    let W:=Q/a^2
    Real.arcosh a ≤ Real.log (2*W)/(2*(k:ℝ)-1) ∧
      a*(a-1)/Q≤(Real.log (2*W))^2/(2*(2*(k:ℝ)-1)^2*W) := by
  dsimp
  let Q:=∑ i,(v i)^2
  let a:=v i0
  let W:=Q/a^2
  let u:=Real.arcosh a
  let d:ℝ:=2*(k:ℝ)-1
  have ha0:0<a:=by dsimp[a];linarith
  have hd:0<d:=by
    have hkr:1≤(k:ℝ):=by exact_mod_cast hk
    dsimp[d];linarith
  have hQ:0<Q:=by
    have hsum:(v i0)^2≤Q:=Finset.single_le_sum (fun i _=>sq_nonneg (v i)) (mem_univ i0)
    exact lt_of_lt_of_le (sq_pos_of_pos ha0) hsum
  have hW:0<W:=by dsimp[W];positivity
  have hu:0≤u:=Real.arcosh_nonneg ha
  have hcosh:Real.cosh u=a:=Real.cosh_arcosh ha
  have htop:=source_cheb_top v i0 k hk hrest hm
  change a^2*(Polynomial.Chebyshev.T ℝ ((2*k-1:ℕ):ℤ)).eval a≤Q at htop
  have hc : (((2*k-1:ℕ):ℤ):ℝ)=d:=by
    push_cast [Nat.cast_sub (show 1≤2*k by omega)]
    rfl
  rw [←hcosh,Polynomial.Chebyshev.T_real_cosh,hc] at htop
  rw [hcosh] at htop
  have hcW:Real.cosh (d*u)≤W:=by
    apply (le_div_iff₀ (sq_pos_of_pos ha0)).2
    linarith only [htop]
  have hexp:Real.exp (d*u)≤2*W:=by
    have h:=Real.exp_pos (-(d*u))
    rw [Real.cosh_eq] at hcW
    linarith
  have hdu: d*u≤Real.log (2*W):=(Real.le_log_iff_exp_le (by positivity)).2 hexp
  have hub:u≤Real.log (2*W)/d:=(le_div_iff₀ hd).2 (by linarith only [hdu])
  have hsq:u^2≤(Real.log (2*W)/d)^2:=by nlinarith [mul_nonneg (sub_nonneg.mpr hub) (show 0≤Real.log (2*W)/d+u by linarith)]
  have hsech:=one_sub_inv_cosh u hu
  rw [hcosh] at hsech
  have hobj:a*(a-1)/Q=(1-a⁻¹)/W:=by dsimp[W];field_simp
  change u≤Real.log (2*W)/d ∧ a*(a-1)/Q≤(Real.log (2*W))^2/(2*d^2*W)
  refine ⟨hub,?_⟩
  rw [hobj]
  have h1: (1-a⁻¹)/W≤(u^2/2)/W:=div_le_div_of_nonneg_right hsech hW.le
  have h2: (u^2/2)/W≤((Real.log (2*W)/d)^2/2)/W:=by
    gcongr
  convert h1.trans h2 using 1
  field_simp

#print axioms source_top_bound
end WangMomentSharp
