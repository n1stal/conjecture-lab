module
public import MomentOptimizerCore

@[expose] public section
open Filter Topology Real
namespace WangMomentSharp

theorem tends_log4_ratio :
    Tendsto (fun k:ℕ=>Real.log (4*(k:ℝ))/(2*(k:ℝ)-1)) atTop (𝓝 0):=by
  have hn:Tendsto (fun k:ℕ=>(k:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
  have h4:Tendsto (fun k:ℕ=>4*(k:ℝ)) atTop atTop :=
    hn.const_mul_atTop (by norm_num : (0:ℝ)<4)
  have h:= (Real.tendsto_pow_log_div_mul_add_atTop (1/2) (-1) 1 (by norm_num)).comp h4
  convert h using 1
  funext k
  simp
  ring

theorem eventually_top_bound_two :
    ∀ᶠ k:ℕ in atTop,Real.cosh (Real.log (4*(k:ℝ))/(2*(k:ℝ)-1))<2:=by
  have h: Tendsto (fun k:ℕ=>Real.cosh (Real.log (4*(k:ℝ))/(2*(k:ℝ)-1))) atTop (𝓝 1):=by
    simpa only [Function.comp_def,Real.cosh_zero] using (Real.continuous_cosh.continuousAt (x:=0)).tendsto.comp tends_log4_ratio
  exact (tendsto_order.1 h).2 2 (by norm_num)

theorem uniform_root_rate (K:ℕ→ℝ)
    (hK:Tendsto (fun n:ℕ=>Real.log (K n)/n) atTop (𝓝 0))
    (ε:ℝ)(hε:0<ε):
    ∃ r:ℝ,1<r∧∀ᶠ n:ℕ in atTop,
      ((1/2:ℝ)-ε)*(n:ℝ)≤((r-1)^2/(4*r))*(2*(n:ℝ)/(r+1)-Real.log (K n)):=by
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
  refine ⟨r,hr,?_⟩
  have hev:∀ᶠ n:ℕ in atTop,Real.log (K n)/n < ε/(2*A):=
    (tendsto_order.1 hK).2 _ (by positivity)
  filter_upwards [hev,eventually_gt_atTop (0:ℕ)] with n hn2 hn
  have hnR:0<(n:ℝ):=by exact_mod_cast hn
  have h2:A*(Real.log (K n)/n)≤ε/2:=by
    have hmul:=mul_le_mul_of_nonneg_left hn2.le hA.le
    convert hmul using 1
    field_simp
  have h3:(1/2:ℝ)-ε≤A*(2/(r+1)-Real.log (K n)/n):=by
    simp only [div_eq_mul_inv,mul_sub,mul_assoc] at hcoef h2 ⊢
    linarith
  have H:=mul_le_mul_of_nonneg_right h3 hnR.le
  change ((1/2:ℝ)-ε)*(n:ℝ)≤A*(2*(n:ℝ)/(r+1)-Real.log (K n))
  convert H using 1
  field_simp

/-- Uniform over all finite list sizes, the normalized mass of every positive
optimizer is eventually at least (1−ε)k. -/
theorem uniform_optimizer_mass (ε:ℝ)(hε:0<ε):
    ∀ᶠ k:ℕ in atTop,∀ (N:ℕ)(τ:Fin N)(x:Fin N→ℝ),
      MomentOptimizer k τ x → 0<momentObjective τ x →
      (1-ε)*(k:ℝ)≤normalizedMass τ x:=by
  let K:ℕ→ℝ:=fun k=>(4*369*32^3:ℝ)*(k:ℝ)^8
  have hK:Tendsto (fun k:ℕ=>Real.log (K k)/k) atTop (𝓝 0):=
    log_polynomial_prefactor _ (by norm_num) _
  obtain ⟨r,hr,hRate⟩:=uniform_root_rate K hK (ε/2) (by positivity)
  filter_upwards [hRate,eventually_top_bound_two,eventually_ge_atTop (1:ℕ)] with k hkRate hkTop hk N τ x hx hc
  let W:=normalizedMass τ x
  have hkR:1≤(k:ℝ):=by exact_mod_cast hk
  have hk0:0<(k:ℝ):=by linarith
  by_cases hw:W<2*(k:ℝ)
  · obtain ⟨h,H⟩:=optimizer_conditions hx hc
    obtain ⟨R⟩:=optimizer_residual_exists hk hx hc H
    have ha:1<x τ:=H.stationarity.top
    obtain ⟨hm2,he,hy1,hrest⟩:=residual_multiplicity_min hk hx.1 ha R
    have htop:=source_top_bound x τ k hk ha.le hrest (feasible_odd_moments hx.1)
    dsimp at htop
    change Real.arcosh (x τ)≤Real.log (2*W)/(2*(k:ℝ)-1) ∧ _ at htop
    have hW0:0<W:=div_pos (feasible_square_pos hx.1) (sq_pos_of_pos (by linarith))
    have hlog:Real.log (2*W)≤Real.log (4*(k:ℝ)):=
      Real.log_le_log (by positivity) (by linarith)
    have hU:=htop.1.trans (div_le_div_of_nonneg_right hlog (by linarith))
    have hcosh:Real.cosh (Real.arcosh (x τ))≤Real.cosh (Real.log (4*(k:ℝ))/(2*(k:ℝ)-1)):=by
      apply Real.cosh_le_cosh.2
      rw [abs_of_nonneg (Real.arcosh_nonneg ha.le),abs_of_nonneg ((Real.arcosh_nonneg ha.le).trans hU)]
      exact hU
    rw [Real.cosh_arcosh ha.le] at hcosh
    have ha2:x τ≤2:=(hcosh.trans hkTop.le)
    have hfinite:=optimizer_finite_mass hk hx hc ha2 hw r hr
    change 1+2*((r-1)^2/(4*r))*(2*(k:ℝ)/(r+1)-Real.log (K k))≤W at hfinite
    change ((1/2:ℝ)-ε/2)*(k:ℝ)≤_ at hkRate
    change (1-ε)*(k:ℝ)≤W
    nlinarith only [hkRate,hfinite]
  · have hp:0≤ε*(k:ℝ):=mul_nonneg hε.le hk0.le
    change (1-ε)*(k:ℝ)≤W
    linarith [le_of_not_gt hw]

#print axioms uniform_optimizer_mass
end WangMomentSharp
