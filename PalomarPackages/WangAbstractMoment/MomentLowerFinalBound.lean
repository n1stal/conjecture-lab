module
public import MomentLowerQ
public import MomentGammaModel

@[expose] public section
namespace WangMomentSharp
open Finset Filter Topology Real Polynomial
noncomputable section
set_option maxHeartbeats 1000000

theorem lower_Q_eventually (C:ℝ)(hC:0≤C)(δ:ℝ)(hδ:0<δ):
    ∀ᶠ n:ℕ in atTop,∀S:Finset ℝ,
      (∑u∈S,u^2)≤(1/2+δ/4)*(n:ℝ)→
      (((S.filter (lowerB n≤·)).card):ℝ)≤C*(lowerLog n)^2 →
      (lowerA n)^2+2*(∑u∈S,u^2)+
      2*((lowerH n:ℝ)-1)*(((S.filter (lowerB n≤·)).card:ℝ)+1)≤(1+δ)*(n:ℝ):=by
  have hA := (tendsto_order.1 lowerA_tendsto).2 2 (by norm_num)
  have hn : ∀ᶠ n:ℕ in atTop, 16/δ≤(n:ℝ):=(tendsto_atTop.1 (tendsto_natCast_atTop_atTop (R:=ℝ))) _
  have hL := (tendsto_atTop.1 lowerLog_atTop) (max 1 (16*(C+1)/δ))
  filter_upwards [hA,hn,hL,lower_params_eventually,eventually_gt_atTop (0:ℕ)] with n ha hn hL hp hn0 S hs hc
  have hnR:0<(n:ℝ):=by exact_mod_cast hn0
  let L:=lowerLog n
  let A:=lowerA n
  let H:ℝ:=lowerH n
  let R:ℝ:=(S.filter (lowerB n≤·)).card
  have hL1:1≤L:=(le_max_left _ _).trans hL
  have hL2:16*(C+1)/δ≤L:=(le_max_right _ _).trans hL
  have hL0:0<L:=by linarith
  have hH1:1≤H:=by
    have :=hp.2.2.2.2.2.2.1
    dsimp[H]
    exact_mod_cast (show 1≤lowerH n by omega)
  have hHupper:H-1≤2*(n:ℝ)/L^4:=by linarith [hp.2.2.2.2.2.2.2.2.2.2]
  have hZ:16*(C+1)≤δ*L^2:=by
    have hh:= (div_le_iff₀ hδ).1 hL2
    nlinarith [mul_nonneg hδ.le (show 0≤L^2-L by nlinarith)]
  have hRbound:R+1≤(C+1)*L^2:=by nlinarith [show 1≤L^2 by nlinarith,hc]
  have htail:2*(H-1)*(R+1)≤δ*(n:ℝ)/4:=by
    calc
      _ ≤ 2*(2*(n:ℝ)/L^4)*((C+1)*L^2) := by
        gcongr
      _ = 4*(n:ℝ)*(C+1)/L^2:=by field_simp;ring
      _ ≤ _ := by
        apply (div_le_iff₀ (by positivity : 0<L^2)).2
        have hh:=mul_le_mul_of_nonneg_left hZ hnR.le
        nlinarith
  have hAsq:A^2≤δ*(n:ℝ)/4:=by
    have hAp:0≤A:=by dsimp[A,lowerA];positivity
    have hA4:A^2≤4:=by nlinarith [mul_nonneg (sub_nonneg.mpr ha.le) (show 0≤A+2 by linarith)]
    have hh:16≤(n:ℝ)*δ:=(div_le_iff₀ hδ).1 hn
    nlinarith
  change A^2+2*(∑u∈S,u^2)+2*(H-1)*(R+1)≤(1+δ)*(n:ℝ)
  linarith

theorem lower_tau_oddlog_ratio:
    Tendsto (fun n:ℕ=>lowerTau n/Real.log (2*(n:ℝ)+1)) atTop (𝓝 1):=by
  have hnat : Tendsto (fun n:ℕ=>(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have harg:Tendsto (fun n:ℕ=>2*(n:ℝ)+1) atTop atTop:=by
    apply tendsto_atTop.2
    intro a
    filter_upwards [(tendsto_atTop.1 hnat) a,eventually_ge_atTop (0:ℕ)] with n hn _
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hodd:Tendsto (fun n:ℕ=>Real.log (2*(n:ℝ)+1)) atTop atTop:=Real.tendsto_log_atTop.comp harg
  have hi:Tendsto (fun n:ℕ=>(Real.log (2*(n:ℝ)+1))⁻¹) atTop (𝓝 0):=
    tendsto_inv_atTop_zero.comp hodd
  have hratio:Tendsto (fun n:ℕ=>lowerLog n/Real.log (2*(n:ℝ)+1)) atTop (𝓝 1):=by
    have hlo : Tendsto (fun n:ℕ=>1-(Real.log (2*(n:ℝ)+1))⁻¹) atTop (𝓝 1):=by simpa using tendsto_const_nhds.sub hi
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
    · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
      have hnR:(1:ℝ)≤n:=by exact_mod_cast hn
      have hpos:0<Real.log (2*(n:ℝ)+1):=Real.log_pos (by linarith)
      have hL:Real.log (2*(n:ℝ)+1)≤lowerLog n+1:=by
        have h := Real.log_le_sub_one_of_pos (show 0<1+1/(2*(n:ℝ)) by positivity)
        have he:2*(n:ℝ)+1=2*(n:ℝ)*(1+1/(2*(n:ℝ))):=by field_simp
        rw [he,Real.log_mul (by positivity) (by positivity)]
        change lowerLog n+Real.log (1+1/(2*(n:ℝ)))≤lowerLog n+1
        have hh:1/(2*(n:ℝ))≤1:=(div_le_one (by positivity)).2 (by linarith)
        linarith
      apply (le_div_iff₀ hpos).2
      rw [sub_mul,one_mul,inv_mul_cancel₀ hpos.ne']
      linarith
    · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
      have hnR:(1:ℝ)≤n:=by exact_mod_cast hn
      have hp:0<Real.log (2*(n:ℝ)+1):=Real.log_pos (by linarith)
      exact (div_le_one hp).2 (Real.log_le_log (by positivity) (by linarith))
  have h:=lowerTau_ratio.mul hratio
  apply (show Tendsto (fun n:ℕ=>(lowerTau n/lowerLog n)*(lowerLog n/Real.log (2*(n:ℝ)+1))) atTop (𝓝 1) by simpa using h).congr'
  filter_upwards [(tendsto_atTop.1 lowerLog_atTop) 1] with n hn
  field_simp

theorem source_gamma_lower_tuple (n N:ℕ)(hn:0<n)(τ:Fin N)(v:Fin N→ℝ)
    (hA:v τ=lowerA n)(hA1:1<lowerA n)
    (hv:∀i≠τ,|v i|≤1)(hm:∀j<n,∑i,(v i)^(2*j+1)=0):
    lowerA n*(lowerA n-1)/momentSquareSum v≤momentGamma n:=by
  obtain ⟨b,_hb,hbm⟩:=Finset.exists_min_image (Finset.univ:Finset (Fin N)) v ⟨τ,mem_univ _⟩
  have hbmin(i:Fin N):v b≤v i:=hbm i (mem_univ i)
  have hmax(i:Fin N):v i≤v τ:=by
    by_cases hi:i=τ
    · subst i;rfl
    · rw[hA]
      exact (abs_le.mp (hv i hi)).2.trans hA1.le
  have hblow:-1≤v b:=by
    by_cases hh:b=τ
    · rw[hh,hA];linarith
    · exact (abs_le.mp (hv b hh)).1
  have ha:0<v τ:=by rw[hA];linarith
  have hQpos:0<momentSquareSum v:=lt_of_lt_of_le (sq_pos_of_pos ha)
    (single_le_sum (f:=fun i=>v i^2) (fun _ _=>sq_nonneg _) (mem_univ τ))
  have h:=source_gamma_lower hn τ b v hbmin hmax hm ha
  rw [hA] at h
  apply le_trans _ h
  apply div_le_div_of_nonneg_right _ hQpos.le
  gcongr
  linarith

#print axioms lower_Q_eventually
#print axioms lower_tau_oddlog_ratio
#print axioms source_gamma_lower_tuple
end
end WangMomentSharp
