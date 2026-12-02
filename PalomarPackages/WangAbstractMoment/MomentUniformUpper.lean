module
public import MomentUniformMass

@[expose] public section
open Filter Topology Real
namespace WangMomentSharp

theorem log_square_over_antitone (A B:ℝ)(hA:0<A)(hAB:A≤B)(hlog:2≤Real.log (2*A)):
    (Real.log (2*B))^2/B≤(Real.log (2*A))^2/A:=by
  have hB:0<B:=hA.trans_le hAB
  let s:=Real.sqrt (B/A)
  have hs:1≤s:=by
    dsimp[s]
    exact (Real.one_le_sqrt).2 ((le_div_iff₀ hA).2 (by simpa using hAB))
  have hs0:0<s:=by linarith
  have hs2:s^2=B/A:=Real.sq_sqrt (by positivity)
  have hL:Real.log (2*B)=Real.log (2*A)+2*Real.log s:=by
    have he:2*B=(2*A)*s^2:=by rw [hs2];field_simp
    rw [he,Real.log_mul (by positivity) (pow_ne_zero _ hs0.ne'),Real.log_pow]
    norm_num
  have hbound:Real.log (2*B)≤s*Real.log (2*A):=by
    have H:=Real.log_le_sub_one_of_pos hs0
    rw [hL]
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hlog)]
  have hlogB:0≤Real.log (2*B):=by
    rw [hL]
    have H:=Real.log_nonneg hs
    linarith
  have hsq:(Real.log (2*B))^2≤(s*Real.log (2*A))^2:=by
    nlinarith [mul_nonneg (sub_nonneg.mpr hbound) (show 0≤s*Real.log (2*A)+Real.log (2*B) by linarith [mul_nonneg hs0.le (show 0≤Real.log (2*A) by linarith)])]
  rw [mul_pow,hs2] at hsq
  apply (div_le_div_iff₀ hB hA).2
  have H:=mul_le_mul_of_nonneg_right hsq hA.le
  field_simp at H
  nlinarith only [H]

theorem uniform_ratio_bound (ε δ:ℝ)(hε:0<ε)(_hδ:0<δ)(hδ1:δ<1)
    (hgap:1<(1+ε)*(1-δ)):
    ∀ᶠ k:ℕ in atTop, (2*(k:ℝ)+3)^3≤(1+ε)*2*(2*(k:ℝ)-1)^2*(1-δ)*(k:ℝ):=by
  have hn:Tendsto (fun k:ℕ=>(k:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
  have hinv:Tendsto (fun k:ℕ=>(k:ℝ)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp hn
  have h1:Tendsto (fun k:ℕ=>2+3*(k:ℝ)⁻¹) atTop (𝓝 2):=by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hinv :
      Tendsto (fun k:ℕ=>3*(k:ℝ)⁻¹) atTop (𝓝 (3*0)))
  have h2:Tendsto (fun k:ℕ=>2-(k:ℝ)⁻¹) atTop (𝓝 2):=by
    simpa using tendsto_const_nhds.sub hinv
  have h1p:Tendsto (fun k:ℕ=>(2+3*(k:ℝ)⁻¹)^3) atTop (𝓝 (8:ℝ)):=by
    convert h1.pow 3 using 1; norm_num
  have h2p:Tendsto (fun k:ℕ=>(2-(k:ℝ)⁻¹)^2) atTop (𝓝 (4:ℝ)):=by
    convert h2.pow 2 using 1; norm_num
  have h2q:Tendsto (fun k:ℕ=>(1+ε)*2*(2-(k:ℝ)⁻¹)^2*(1-δ)) atTop
      (𝓝 ((1+ε)*8*(1-δ))):=by
    convert (tendsto_const_nhds.mul h2p).mul tendsto_const_nhds using 1; ring
  have hB:8<(1+ε)*8*(1-δ):=by nlinarith
  have hevent:=h1p.eventually_lt h2q hB
  filter_upwards [hevent,eventually_gt_atTop (0:ℕ)] with k H hk
  have hkR:0<(k:ℝ):=by exact_mod_cast hk
  have HH:=mul_le_mul_of_nonneg_right H.le (show 0≤(k:ℝ)^3 by positivity)
  convert HH using 1 <;> field_simp

/-- Entire asymptotic upper bound, uniform over all finite list lengths.
This is proved under the relaxed odd moments 3,5,...,2k+1, so it also
applies under the original additional first-moment condition. -/
theorem uniform_feasible_upper (ε:ℝ)(hε:0<ε):
    ∀ᶠ k:ℕ in atTop,∀ (N:ℕ)(τ:Fin N)(x:Fin N→ℝ),
      MomentFeasible k τ x →
      momentObjective τ x≤(1+ε)*(Real.log (2*(k:ℝ)+3))^2/(2*(k:ℝ)+3)^3:=by
  let δ:=ε/(2*(1+ε))
  have hδ:0<δ:=by dsimp[δ];positivity
  have hδ1:δ<1:=by
    dsimp[δ]
    exact (div_lt_one (by positivity)).2 (by linarith)
  have hgap:1<(1+ε)*(1-δ):=by
    have hδe:δ*(2*(1+ε))=ε:=by dsimp[δ];field_simp
    nlinarith only [hδe,hε]
  have hM:=uniform_optimizer_mass δ hδ
  have hratio:=uniform_ratio_bound ε δ hε hδ hδ1 hgap
  have hlog:∀ᶠ k:ℕ in atTop,2≤Real.log (2*(1-δ)*(k:ℝ)):=by
    have hn:Tendsto (fun k:ℕ=>(k:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
    have hT:Tendsto (fun k:ℕ=>2*(1-δ)*(k:ℝ)) atTop atTop:=hn.const_mul_atTop (by positivity)
    have hL:=Real.tendsto_log_atTop.comp hT
    exact hL.eventually_ge_atTop 2
  filter_upwards [hM,hratio,hlog,eventually_ge_atTop (1:ℕ)] with k hmk hrk hlk hk N τ x hx
  have hkR:1≤(k:ℝ):=by exact_mod_cast hk
  have hk0:0<(k:ℝ):=by linarith
  have hb:0≤(1+ε)*(Real.log (2*(k:ℝ)+3))^2/(2*(k:ℝ)+3)^3:=by positivity
  obtain ⟨z,hz,hobj⟩:=exists_momentOptimizer (by omega : 0<k) τ x hx
  apply hobj.trans
  by_cases hc:0<momentObjective τ z
  · let W:=normalizedMass τ z
    let A:ℝ:=(1-δ)*(k:ℝ)
    have hA:0<A:=mul_pos (sub_pos.mpr hδ1) hk0
    have hAW:A≤W:=hmk N τ z hz hc
    obtain ⟨h,H⟩:=optimizer_conditions hz hc
    obtain ⟨R⟩:=optimizer_residual_exists hk hz hc H
    have ha:1<z τ:=H.stationarity.top
    obtain ⟨_,_,_,hrest⟩:=residual_multiplicity_min hk hz.1 ha R
    have htop:=source_top_bound z τ k hk ha.le hrest (feasible_odd_moments hz.1)
    have htop := htop.2
    change momentObjective τ z≤(Real.log (2*W))^2/(2*(2*(k:ℝ)-1)^2*W) at htop
    have hmono:=log_square_over_antitone A W hA hAW (by simpa [A,mul_assoc] using hlk)
    let d:=2*(2*(k:ℝ)-1)^2
    have hd:0<d:=by
      dsimp[d]
      exact mul_pos (by norm_num) (sq_pos_of_pos (by linarith))
    have h1:momentObjective τ z≤((Real.log (2*A))^2/A)/d:=by
      have h2:=div_le_div_of_nonneg_right hmono hd.le
      have he: (Real.log (2*W))^2/(d*W)=((Real.log (2*W))^2/W)/d:=by ring
      change momentObjective τ z≤(Real.log (2*W))^2/(d*W) at htop
      rw [he] at htop
      exact htop.trans h2
    have hlogG:Real.log (2*A)≤Real.log (2*(k:ℝ)+3):=
      Real.log_le_log (by positivity) (by dsimp[A];nlinarith [mul_nonneg hδ.le hk0.le])
    have hlogA:0≤Real.log (2*A):=by
      have hh:2≤Real.log (2*A):=by simpa[A,mul_assoc] using hlk
      linarith
    have hs:(Real.log (2*A))^2≤(Real.log (2*(k:ℝ)+3))^2:=by
      nlinarith [mul_nonneg (sub_nonneg.mpr hlogG) (show 0≤Real.log (2*A)+Real.log (2*(k:ℝ)+3) by linarith)]
    have h2:((Real.log (2*A))^2/A)/d≤((Real.log (2*(k:ℝ)+3))^2/A)/d:=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hs hA.le) hd.le
    have h3:((Real.log (2*(k:ℝ)+3))^2/A)/d≤
        (1+ε)*(Real.log (2*(k:ℝ)+3))^2/(2*(k:ℝ)+3)^3:=by
      rw [div_div]
      apply (div_le_div_iff₀ (mul_pos hA hd) (by positivity)).2
      have he:(1+ε)*(A*d)=(1+ε)*2*(2*(k:ℝ)-1)^2*(1-δ)*(k:ℝ):=by dsimp[A,d];ring
      have H:=mul_le_mul_of_nonneg_right hrk (sq_nonneg (Real.log (2*(k:ℝ)+3)))
      rw [←he] at H
      nlinarith only [H]
    exact h1.trans (h2.trans h3)
  · exact (le_of_not_gt hc).trans hb

#print axioms uniform_feasible_upper
end WangMomentSharp
