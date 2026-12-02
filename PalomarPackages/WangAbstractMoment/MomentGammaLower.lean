module
public import MomentLowerFinalBound

@[expose] public section
namespace WangMomentSharp
open Finset Filter Topology Real Polynomial MeasureTheory
noncomputable section
set_option maxHeartbeats 1000000

def LowerGoodRoots (n:ℕ)(S:Finset ℝ)(C:ℝ):Prop :=
  S.card=n ∧ (∀u∈S,0<u∧u<1) ∧
  (∀j<n,(∫t in 0..1,(if lowerB n≤t then (lowerH n:ℝ) else 1)*tailSign ((jumpRootPoly S).eval (t^2))*t^(2*j))+
    ∫t in 1..lowerA n,t^(2*j)=0) ∧
  (∀x∈Set.Icc 0 1,|(jumpRootPoly S).eval x|≤(1152*(n:ℝ)^3)*(1/4:ℝ)^n) ∧
  (((S.filter (lowerB n≤·)).card):ℝ)≤C*(lowerLog n)^2

theorem gamma_lower_of_good_roots (C:ℝ)(hC:0≤C)
    (hgood:∀ᶠ n:ℕ in atTop,∃S:Finset ℝ,LowerGoodRoots n S C)
    (ε:ℝ)(hε:0<ε):
    ∀ᶠ n:ℕ in atTop,(1-ε)*(Real.log (2*(n:ℝ)+1))^2/(2*(n:ℝ)+1)^3≤momentGamma n:=by
  by_cases he:1≤ε
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hh : (1-ε)*(Real.log (2*(n:ℝ)+1))^2/(2*(n:ℝ)+1)^3≤0 := by
      apply div_nonpos_of_nonpos_of_nonneg
      · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
      · positivity
    exact hh.trans (momentGamma_nonneg hn)
  have he':ε<1:=lt_of_not_ge he
  let δ:=ε/4
  have hδ:0<δ:=by dsimp[δ];positivity
  have hcoef:(1-ε)*(1+δ)<1:=by dsimp[δ];nlinarith [sq_nonneg ε]
  have hR := (tendsto_order.1 (lower_tau_oddlog_ratio.pow 2)).1 ((1-ε)*(1+δ)) (by simpa using hcoef)
  let K:=fun n:ℕ=>1152*(n:ℝ)^3
  have hK:=log_polynomial_prefactor 1152 (by norm_num) 3
  have hKpos : ∀ᶠ n:ℕ in atTop,0<K n:=by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    dsimp[K]
    positivity
  have hMean := lower_root_mean_uniform K hK hKpos (δ/4) (by positivity)
  have hQ := lower_Q_eventually C hC δ hδ
  filter_upwards [hgood,hMean,hQ,lower_params_eventually,lowerA_numerator_eventual,hR,eventually_gt_atTop (0:ℕ)]
    with n hgood hMean hQ hp hNum hR hn
  obtain ⟨S,hcard,hS,horth,hsup,hcount⟩:=hgood
  obtain ⟨hL,ht,htL,ha,hb,hb1,hH,hdle,hdgt,hHle,hHgt⟩:=hp
  obtain ⟨N,τ,v,hvA,hv,hm,hQv⟩:=weighted_jump_tuple S (lowerA n) (lowerB n) (lowerH n) n ha hb hb1 (by omega) hS horth
  have hMeanS := hMean S hcard hS hsup
  have hQ' : momentSquareSum v≤(1+δ)*(n:ℝ):=hQv.trans (hQ S hMeanS hcount)
  have hQpos:0<momentSquareSum v:=by
    have hle:v τ^2≤momentSquareSum v:=single_le_sum (f:=fun i=>v i^2) (fun _ _=>sq_nonneg _) (mem_univ τ)
    rw[hvA] at hle
    nlinarith only [hle,ha,sq_nonneg (lowerA n-1)]
  have hGamma:=source_gamma_lower_tuple n N hn τ v hvA ha hv hm
  have hnR:0<(n:ℝ):=by exact_mod_cast hn
  have hlog:0<Real.log (2*(n:ℝ)+1):=Real.log_pos (by linarith)
  have hR' : (1-ε)*(1+δ)*(Real.log (2*(n:ℝ)+1))^2≤(lowerTau n)^2 :=by
    have hh : (1-ε)*(1+δ)≤(lowerTau n/Real.log (2*(n:ℝ)+1))^2 := hR.le
    rw [div_pow] at hh
    exact (le_div_iff₀ (sq_pos_of_pos hlog)).1 hh
  calc
    _ ≤ (1-ε)*(Real.log (2*(n:ℝ)+1))^2/(8*(n:ℝ)^3) := by
      gcongr
      nlinarith [mul_nonneg (sq_nonneg (n:ℝ)) (show 0≤(n:ℝ) by positivity)]
    _ ≤ (lowerTau n)^2/(8*(1+δ)*(n:ℝ)^3) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      have hh := mul_le_mul_of_nonneg_right hR' (show 0≤8*(n:ℝ)^3 by positivity)
      nlinarith
    _ = ((lowerTau n)^2/(8*(n:ℝ)^2))/((1+δ)*(n:ℝ)):=by field_simp
    _ ≤ (lowerA n*(lowerA n-1))/momentSquareSum v :=by
      gcongr
    _ ≤ momentGamma n := hGamma

#print axioms gamma_lower_of_good_roots
end
end WangMomentSharp
