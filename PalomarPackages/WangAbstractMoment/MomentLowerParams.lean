module
public import MomentAsymptotic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section
namespace WangMomentSharp
open Filter Topology Real
noncomputable section

def lowerLog (n:ℕ):ℝ:=Real.log (2*(n:ℝ))
def lowerTau (n:ℕ):ℝ:=lowerLog n-8*Real.log (lowerLog n)
def lowerA (n:ℕ):ℝ:=Real.cosh (lowerTau n/(2*(n:ℝ)))
def lowerB (n:ℕ):ℝ:=1-(lowerLog n)^4/(4*(n:ℝ)^2)
def lowerH (n:ℕ):ℕ:=⌈2*(n:ℝ)/(lowerLog n)^4⌉₊
def lowerD (n:ℕ):ℕ:=⌊2*(n:ℝ)/(lowerLog n)⌋₊

theorem lowerLog_atTop : Tendsto lowerLog atTop atTop:=by
  unfold lowerLog
  exact Real.tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop (by norm_num))

theorem lowerLog_pow_div (p:ℕ):
    Tendsto (fun n:ℕ=>(lowerLog n)^p/(n:ℝ)) atTop (𝓝 0):=by
  have h: Tendsto (fun x:ℝ=>Real.log x^p/x) atTop (𝓝 0):=by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 p one_ne_zero
  have hn:Tendsto (fun n:ℕ=>2*(n:ℝ)) atTop atTop:=
    (tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop (by norm_num)
  have h' := (h.comp hn).const_mul 2
  apply (show Tendsto (fun n:ℕ=>2*(Real.log (2*(n:ℝ))^p/(2*(n:ℝ)))) atTop (𝓝 0) from by simpa using h').congr
  intro n
  unfold lowerLog
  ring

theorem lowerLoglog_div :
    Tendsto (fun n:ℕ=>Real.log (lowerLog n)/lowerLog n) atTop (𝓝 0):=by
  have h : Tendsto (fun x:ℝ=>Real.log x/x) atTop (𝓝 0):=by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  exact h.comp lowerLog_atTop

theorem lowerTau_ratio :
    Tendsto (fun n:ℕ=>lowerTau n/lowerLog n) atTop (𝓝 1):=by
  have h: Tendsto (fun n:ℕ=>1-8*(Real.log (lowerLog n)/lowerLog n)) atTop (𝓝 (1-8*0)):=
    tendsto_const_nhds.sub (lowerLoglog_div.const_mul 8)
  have h' : Tendsto (fun n:ℕ=>1-8*(Real.log (lowerLog n)/lowerLog n)) atTop (𝓝 1):=by simpa using h
  apply h'.congr'
  filter_upwards [(tendsto_atTop.1 lowerLog_atTop) 1] with n hn
  unfold lowerTau
  field_simp [ne_of_gt (by linarith : 0<lowerLog n)]

theorem lowerTau_div :
    Tendsto (fun n:ℕ=>lowerTau n/(2*(n:ℝ))) atTop (𝓝 0):=by
  have hlog : Tendsto (fun n:ℕ=>lowerLog n/(n:ℝ)) atTop (𝓝 0):=by simpa using lowerLog_pow_div 1
  have h: Tendsto (fun n:ℕ=>(lowerTau n/lowerLog n)*(lowerLog n/(n:ℝ))/2) atTop (𝓝 0):=by
    simpa using (lowerTau_ratio.mul hlog).div_const 2
  apply h.congr'
  filter_upwards [(tendsto_atTop.1 lowerLog_atTop) 1,eventually_gt_atTop (0:ℕ)] with n hL hn
  have hLn:lowerLog n≠0:=by linarith
  have hnR:(n:ℝ)≠0:=by exact_mod_cast hn.ne'
  field_simp [hLn,hnR]

theorem lowerA_tendsto : Tendsto lowerA atTop (𝓝 1):=by
  unfold lowerA
  simpa [Function.comp_def] using Real.continuous_cosh.continuousAt.tendsto.comp lowerTau_div

theorem lowerB_params :
    ∀ᶠ n:ℕ in atTop,0<lowerB n ∧ lowerB n<1:=by
  have h := (tendsto_order.1 (lowerLog_pow_div 2)).2 1 (by norm_num)
  filter_upwards [h,(tendsto_atTop.1 lowerLog_atTop) 1,eventually_gt_atTop (0:ℕ)] with n hn hL hn0
  have hnR:0<(n:ℝ):=by exact_mod_cast hn0
  have hL0:0<lowerLog n:=by linarith
  have he:(lowerLog n)^4/(4*(n:ℝ)^2)=(lowerLog n^2/(n:ℝ))^2/4:=by field_simp
  have hnonneg:0≤lowerLog n^2/(n:ℝ):=by positivity
  have hs: (lowerLog n^2/(n:ℝ))^2<1:=by nlinarith
  unfold lowerB
  rw [he]
  constructor
  · linarith
  · have hp:0<lowerLog n^2/(n:ℝ):=by positivity
    nlinarith [sq_pos_of_pos hp]

theorem lower_params_eventually :
    ∀ᶠ n:ℕ in atTop,1≤lowerLog n ∧ 0<lowerTau n ∧ lowerTau n≤lowerLog n ∧
      1<lowerA n ∧ 0<lowerB n ∧ lowerB n<1 ∧ 2≤lowerH n ∧
      (lowerD n:ℝ)≤2*(n:ℝ)/lowerLog n ∧
      2*(n:ℝ)/lowerLog n<(lowerD n:ℝ)+1 ∧
      2*(n:ℝ)/(lowerLog n)^4≤lowerH n ∧
      (lowerH n:ℝ)<2*(n:ℝ)/(lowerLog n)^4+1:=by
  have hTau:= (tendsto_order.1 lowerTau_ratio).1 (1/2:ℝ) (by norm_num)
  have hH:= (tendsto_order.1 (lowerLog_pow_div 4)).2 1 (by norm_num)
  filter_upwards [(tendsto_atTop.1 lowerLog_atTop) 1,hTau,hH,lowerB_params,eventually_gt_atTop (0:ℕ)]
    with n hL ht hh hb hn
  have hL0:0<lowerLog n:=by linarith
  have hnR:0<(n:ℝ):=by exact_mod_cast hn
  have hτ0:0<lowerTau n:=by
    apply (div_pos_iff_of_pos_right hL0).mp
    linarith
  have hτL:lowerTau n≤lowerLog n:=by unfold lowerTau; linarith [Real.log_nonneg hL]
  have hH2:2≤lowerH n:=by
    have hpos:0<(lowerLog n)^4:=by positivity
    have hsmall:(lowerLog n)^4<(n:ℝ):=by simpa using (div_lt_iff₀ hnR).mp hh
    have hR:2<2*(n:ℝ)/(lowerLog n)^4:= (lt_div_iff₀ hpos).mpr (by linarith)
    have Hle:2*(n:ℝ)/(lowerLog n)^4≤(lowerH n:ℝ):=Nat.le_ceil _
    exact_mod_cast (show (2:ℝ)≤(lowerH n:ℝ) by linarith)
  refine ⟨hL,hτ0,hτL,?_,hb.1,hb.2,hH2,?_,?_,?_,?_⟩
  · exact Real.one_lt_cosh.mpr (ne_of_gt (div_pos hτ0 (by positivity)))
  · exact Nat.floor_le (by positivity)
  · exact Nat.lt_floor_add_one _
  · exact Nat.le_ceil _
  · exact Nat.ceil_lt_add_one (by positivity)

lemma cosh_minus_one_lower (x:ℝ)(hx:0≤x):x^2/2≤Real.cosh x-1:=by
  have hs:x/2≤Real.sinh (x/2):=Real.self_le_sinh_iff.mpr (by linarith)
  have hs0:0≤Real.sinh (x/2):=by linarith
  have H:=Real.cosh_two_mul (x/2)
  have HH:=Real.cosh_sq_sub_sinh_sq (x/2)
  rw [show 2*(x/2)=x by ring] at H
  nlinarith [mul_nonneg (sub_nonneg.mpr hs) (show 0≤Real.sinh (x/2)+x/2 by positivity)]

theorem lowerA_numerator_eventual :
    ∀ᶠ n:ℕ in atTop,(lowerTau n)^2/(8*(n:ℝ)^2)≤lowerA n*(lowerA n-1):=by
  filter_upwards [lower_params_eventually,eventually_gt_atTop (0:ℕ)] with n hp hn
  have h:=cosh_minus_one_lower (lowerTau n/(2*(n:ℝ))) (by positivity [hp.2.1])
  have he:(lowerTau n/(2*(n:ℝ)))^2/2=(lowerTau n)^2/(8*(n:ℝ)^2):=by ring
  rw [he] at h
  change (lowerTau n)^2/(8*(n:ℝ)^2)≤lowerA n-1 at h
  have ha:1<lowerA n:=hp.2.2.2.1
  exact h.trans (by nlinarith [sq_nonneg (lowerA n-1)])

#print axioms lower_params_eventually
#print axioms lowerA_numerator_eventual
end
end WangMomentSharp
