module
public import MomentLowerDualParams
public import MomentLowerSimple
public import MomentLowerSupNorm
public import MomentGammaLower

@[expose] public section
namespace WangMomentSharp
open Filter Topology Real Polynomial MeasureTheory Finset
noncomputable section
set_option maxHeartbeats 1000000

theorem lower_roots_eventually (C:ℝ)
    (hcount:∀ᶠ n:ℕ in atTop,∀S:Finset ℝ,S.card=n→(∀u∈S,0<u∧u<1)→
      (∀j<n,(∫t in 0..1,(if lowerB n≤t then (lowerH n:ℝ) else 1)*tailSign ((jumpRootPoly S).eval (t^2))*t^(2*j))+
        ∫t in 1..lowerA n,t^(2*j)=0)→
      (((S.filter (lowerB n≤·)).card):ℝ)≤C*(lowerLog n)^2):
    ∀ᶠ n:ℕ in atTop,∃S:Finset ℝ,LowerGoodRoots n S C := by
  filter_upwards [lower_params_eventually,lower_dual_eventually,hcount,eventually_ge_atTop (1:ℕ)] with n hp hlam hc hn
  obtain ⟨hL,ht,htL,ha,hb,hb1,hH,hdle,hdgt,hHle,hHgt⟩:=hp
  let a:=lowerA n
  let b:=lowerB n
  let H:ℝ:=lowerH n
  let u:=lowerTau n/(2*(n:ℝ))
  let d:=lowerD n
  let lam:=dualBound n d b H u
  have hu:0≤u:=by dsimp[u];positivity
  have hH1:1≤H:=by dsimp[H];exact_mod_cast (show 1≤lowerH n by omega)
  have hH0:0<H:=by linarith
  have hdual(p:ℝ[X])(hp:p.natDegree≤n):|lowerLinear a p|≤lam*lowerNorm b H p:=lower_dual n d b H u hb hb1.le hH0 hu p hp
  have hlt:lam<1:=by linarith
  obtain ⟨S,hSn,hS,hmonic,hdeg,hmin,horthP⟩:=lower_minimizer_orthogonal n a b H lam hb hb1.le hH0.le hlt hdual
  have horth:∀j<n,(∫t in 0..1,(if lowerB n≤t then (lowerH n:ℝ) else 1)*tailSign ((jumpRootPoly S).eval (t^2))*t^(2*j))+
      ∫t in 1..lowerA n,t^(2*j)=0:=by
    intro j hj
    have hdegj:((X:ℝ[X])^j).degree<n:=by rw[degree_X_pow];exact_mod_cast hj
    have h := horthP ((X:ℝ[X])^j) hdegj
    simpa [lowerLinear,eval_pow,pow_mul] using h
  have hsup := lower_minimizer_sup_norm n hn a b H lam hb hb1.le hH1 hlam hdual (jumpRootPoly S) hmonic hdeg hmin
  have hnR:1≤(n:ℝ):=by exact_mod_cast hn
  have hHupper:H≤3*(n:ℝ):=by
    have h1:1≤(lowerLog n)^4:=one_le_pow₀ hL
    have h2:2*(n:ℝ)/(lowerLog n)^4≤2*(n:ℝ):=(div_le_iff₀ (by positivity)).2 (by nlinarith)
    linarith
  refine ⟨S,hSn,hS,horth,?_,hc S hSn hS horth⟩
  intro x hx
  apply (hsup x hx).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  nlinarith [mul_nonneg (sq_nonneg (n:ℝ)) (sub_nonneg.mpr hHupper)]

#print axioms lower_roots_eventually
end
end WangMomentSharp
