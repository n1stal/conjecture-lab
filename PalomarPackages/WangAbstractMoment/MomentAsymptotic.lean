module
public import MomentFiniteCore
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
open Filter Topology Real
namespace WangMomentSharp

/-- The explicit finite bound forces average root at least one half in
the limit, whenever the comparison prefactor has subexponential growth. -/
theorem asymptotic_root_mean (S K:ℕ→ℝ)
    (hK:Tendsto (fun n:ℕ=>Real.log (K n)/n) atTop (𝓝 0))
    (h:∀ r:ℝ,1<r→∀ᶠ n:ℕ in atTop,
      ((r-1)^2/(4*r))*(2*(n:ℝ)/(r+1)-Real.log (K n))≤S n)
    (ε:ℝ)(hε:0<ε):
    ∀ᶠ n:ℕ in atTop,(1/2:ℝ)-ε ≤ S n/n := by
  let r:ℝ:=1+4/ε
  have hr:1<r:=by dsimp[r];linarith [div_pos (by norm_num : (0:ℝ)<4) hε]
  have hr0:0<r:=by linarith
  let A:ℝ:=(r-1)^2/(4*r)
  have hA:0<A:=by dsimp[A];positivity
  have hcoef:(1/2:ℝ)-ε/2≤A*2/(r+1):=by
    have hgap:(1/2:ℝ)-A*2/(r+1)=(3*r-1)/(2*r*(r+1)):=by dsimp[A];field_simp;ring
    have hupper:(3*r-1)/(2*r*(r+1))≤3/(2*r):=by
      apply (div_le_div_iff₀ (by positivity : 0<2*r*(r+1)) (by positivity : 0<2*r)).2
      nlinarith
    have hsmall:3/(2*r)≤ε/2:=by
      apply (div_le_iff₀ (by positivity : 0<2*r)).2
      have he:ε*r=ε+4:=by dsimp[r];field_simp
      nlinarith
    linarith
  have hev : ∀ᶠ n:ℕ in atTop,Real.log (K n)/n < ε/(2*A) :=
    (tendsto_order.1 hK).2 _ (by positivity)
  filter_upwards [h r hr,hev,eventually_gt_atTop (0:ℕ)] with n hn1 hn2 hn
  have hnR:0<(n:ℝ):=by exact_mod_cast hn
  have h1: A*(2/(r+1)-Real.log (K n)/n)≤S n/n:=by
    apply (le_div_iff₀ hnR).2
    change A*(2*(n:ℝ)/(r+1)-Real.log (K n))≤S n at hn1
    convert hn1 using 1
    field_simp
  have h2:A*(Real.log (K n)/n)≤ε/2:=by
    have hmul:=mul_le_mul_of_nonneg_left hn2.le hA.le
    convert hmul using 1
    field_simp
  simp only [div_eq_mul_inv, mul_sub, mul_assoc] at hcoef h1 h2 ⊢
  linarith

theorem log_polynomial_prefactor (C:ℝ)(hC:0<C)(d:ℕ) :
    Tendsto (fun n:ℕ=>Real.log (C*(n:ℝ)^d)/(n:ℝ)) atTop (𝓝 0) := by
  have hnat : Tendsto (fun n:ℕ=>(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlogR : Tendsto (fun x:ℝ=>Real.log x/x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hlog := hlogR.comp hnat
  have hconst:Tendsto (fun n:ℕ=>Real.log C/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hnat
  have hcombine := hconst.add (tendsto_const_nhds.mul hlog :
    Tendsto (fun n:ℕ=>(d:ℝ)*(Real.log (n:ℝ)/(n:ℝ))) atTop (𝓝 ((d:ℝ)*0)))
  simp only [mul_zero,add_zero] at hcombine
  apply hcombine.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hnR : 0<(n:ℝ):=by exact_mod_cast hn
  change Real.log C/(n:ℝ)+(d:ℝ)*(Real.log (n:ℝ)/(n:ℝ))=
    Real.log (C*(n:ℝ)^d)/(n:ℝ)
  rw [Real.log_mul hC.ne' (pow_ne_zero _ hnR.ne'),Real.log_pow]
  ring

#print axioms asymptotic_root_mean
#print axioms log_polynomial_prefactor
end WangMomentSharp
