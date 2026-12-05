module
public import ESSOrliczEnvelope

@[expose] public section
namespace ESS1967
open Finset BenkoskiErdos1974
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 450000

def orliczGaussianErr (r:ℕ):ℝ:=Real.exp (-((r:ℝ)^2/16))/((r:ℝ)+3)

def orliczShadowProb (A:Set ℕ) (x:ℕ→ℝ) (i:ℕ):ℝ:=
  eventProb (orliczPrimePrefix (x i)) reciprocalBernoulli
    (orliczBandShadow A (orliczPrimePrefix (orliczPrev x i)))

lemma orlicz_shadow_nonneg (A:Set ℕ) (x:ℕ→ℝ) (i:ℕ) :
    0≤orliczShadowProb A x i:=
  eventProb_nonneg (fun p _=>reciprocalBernoulli_bounds p) _

lemma orlicz_normalized_band {A:Set ℕ}{x y:ℝ}(hA:PrimitiveSquarefree A)
    (hy:100≤y) (hyx:y≤x):
    let p:=eventProb (orliczPrimePrefix x) reciprocalBernoulli
      (orliczBandExact A (orliczPrimePrefix y))
    normalizedBelowReal A x≤18*Real.sqrt (prescribedL x)*p+
      18*Real.sqrt (prescribedL x)*(Real.log y/Real.log x):=by
  dsimp only
  let p:=eventProb (orliczPrimePrefix x) reciprocalBernoulli
      (orliczBandExact A (orliczPrimePrefix y))
  let u:=Real.sqrt (prescribedL x)
  have hx:100≤x:=hy.trans hyx
  have hl:=orlicz_log_ge_one hx
  have hpos:0<Real.log x:=by linarith
  have hp:0≤p:=eventProb_nonneg (fun a _=>reciprocalBernoulli_bounds a) _
  have he:=orlicz_reciprocal_band_le hA (orlicz_prefix_mono hyx)
  have hP:primeEulerProduct (orliczPrimePrefix x)≤18*Real.log x:=
    (orlicz_prefix_envelope hx).2.2
  have hQ:primeEulerProduct (orliczPrimePrefix y)≤18*Real.log y:=
    (orlicz_prefix_envelope hy).2.2
  have hb:reciprocalBelowReal A x≤(18*Real.log x)*p+18*Real.log y:=by
    change reciprocalBelowReal A x≤primeEulerProduct (orliczPrimePrefix x)*p+
      primeEulerProduct (orliczPrimePrefix y) at he
    exact he.trans (add_le_add (mul_le_mul_of_nonneg_right hP hp) hQ)
  change u/Real.log x*reciprocalBelowReal A x≤18*u*p+18*u*(Real.log y/Real.log x)
  calc
    _≤u/Real.log x*(18*Real.log x*p+18*Real.log y):=
      mul_le_mul_of_nonneg_left hb (by dsimp [u]; positivity)
    _=_:=by field_simp

lemma orlicz_log_ratio {x y:ℝ}(hx:1<x) (hy:1<y):
    Real.log y/Real.log x=Real.exp (prescribedL y-prescribedL x):=by
  rw [Real.exp_sub,prescribedL,prescribedL,Real.exp_log (Real.log_pos hy),
    Real.exp_log (Real.log_pos hx)]

lemma orlicz_scalar_decay {d L:ℝ}(hd:0<d) (hL:1≤L):
    Real.sqrt L*Real.exp (-d*L)≤(1/d)/Real.sqrt L:=by
  have hu:0<Real.sqrt L:=Real.sqrt_pos.2 (by linarith)
  have he:0<Real.exp (d*L):=Real.exp_pos _
  have hs:Real.sqrt L^2=L:=Real.sq_sqrt (by linarith)
  have hb:d*L≤Real.exp (d*L):=by linarith [Real.add_one_le_exp (d*L)]
  rw [neg_mul,Real.exp_neg]
  apply (le_div_iff₀ hu).2
  rw [show Real.sqrt L*(Real.exp (d*L))⁻¹*Real.sqrt L=L/(Real.exp (d*L)) by
    calc
      _ = (Real.sqrt L)^2 / Real.exp (d*L) := by ring
      _ = _ := by rw [hs]]
  apply (div_le_div_iff₀ he hd).2
  linarith

/-- All constants depend only on geometric separation; every finite index
can choose a different positive integer tail parameter. -/
theorem orlicz_global_point (c:ℝ) (hc:0<c) :
    ∃ C:ℝ,0<C ∧ ∀ (x:ℕ→ℝ) (hx:∀i,100<x i)
      (hg:orliczSeparated c x) (A:Set ℕ) (hA:PrimitiveSquarefree A) (i r:ℕ),
      8≤r →
      normalizedBelowReal A (x i)/((r:ℝ)+3)≤
        C*(orliczShadowProb A x i+orliczGaussianErr r+
          (Real.sqrt (prescribedL (x i)))⁻¹):=by
  let d:=1-1/(1+c)
  let C0:=7+prescribedL 100
  let H0:=2*C0/d
  let g:=Real.sqrt (2/d)
  let E:=Real.exp (prescribedL 100)
  have hd:0<d:=by
    dsimp [d]
    have hh:1/(1+c)<1:=(div_lt_one (by linarith : 0<1+c)).2 (by linarith)
    linarith
  have hC0:0<C0:=by dsimp [C0]; linarith [orlicz_loglog_ge_one (show (100:ℝ)≤100 by rfl)]
  have hg0:0<g:=by dsimp [g]; positivity
  have hE:0<E:=Real.exp_pos _
  have hH0:0<H0:=by dsimp [H0]; positivity
  let C:=300*(1+g+H0+E/d)
  have hC:0<C:=by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro x hx hg A hA i r hr
  let L:=prescribedL (x i)
  let u:=Real.sqrt L
  let y:=orliczPrev x i
  let P:=orliczPrimePrefix (x i)
  let Q:=orliczPrimePrefix y
  let p:=eventProb P reciprocalBernoulli (orliczBandExact A Q)
  let a:=orliczShadowProb A x i
  let e:=Real.exp (-((r:ℝ)^2/16))
  let v:ℝ:=(r:ℝ)+3
  have hv : 1 ≤ v := by
    dsimp [v]
    have hr0 : (0:ℝ) ≤ r := by positivity
    linarith
  have hv0:0<v:=by linarith
  have hL:1≤L:=orlicz_loglog_ge_one (hx i).le
  have hu:0<u:=Real.sqrt_pos.2 (by linarith)
  have hu2:u^2=L:=Real.sq_sqrt (by linarith)
  have hp0:0≤p:=eventProb_nonneg (fun q _=>reciprocalBernoulli_bounds q) _
  have hp1:p≤1:=by
    change eventProb P reciprocalBernoulli (orliczBandExact A Q)≤1
    rw [←eventProb_univ P reciprocalBernoulli]
    exact eventProb_mono (fun q _=>reciprocalBernoulli_bounds q) (fun _ _ _=>trivial)
  have ha0:0≤a:=orlicz_shadow_nonneg A x i
  have he0:0<e:=Real.exp_pos _
  have hm:=orlicz_seq_mono hc hx hg
  have hy:=orlicz_prev_ge hx i
  have hyx:=orlicz_prev_le hx hm i
  have hQP:=orlicz_prefix_mono hyx
  have hb:=orlicz_normalized_band hA hy hyx
  change normalizedBelowReal A (x i)≤18*u*p+18*u*(Real.log y/Real.log (x i)) at hb
  have hrat:Real.log y/Real.log (x i)≤1:=
    (div_le_one (by linarith [orlicz_log_ge_one (hx i).le])).2
      (Real.log_le_log (by linarith) hyx)
  have hrat0:0≤Real.log y/Real.log (x i):=
    div_nonneg (by linarith [orlicz_log_ge_one hy])
      (by linarith [orlicz_log_ge_one (hx i).le])
  change normalizedBelowReal A (x i)/v≤C*(a+e/v+u⁻¹)
  have hC1:36*H0≤C:=by dsimp [C]; nlinarith [div_nonneg hE.le hd.le]
  have hC2:288*g≤C:=by dsimp [C]; nlinarith [div_nonneg hE.le hd.le]
  have hC3:18*g≤C:=by linarith
  have hC4:18*(E/d)≤C:=by dsimp [C]; nlinarith [div_nonneg hE.le hd.le]
  by_cases hlarge:H0≤L
  · have hprev:=orlicz_prev_log_bound hc hx hg i
    change prescribedL y≤L/(1+c)+prescribedL 100 at hprev
    have hrel:L/(1+c)=(1-d)*L:=by dsimp [d]; ring
    rw [hrel] at hprev
    have hh:=orlicz_band_harmonic hx hm i
    change L-prescribedL y-7≤harmMass (P\Q) at hh
    have hld:d*L/2≤harmMass (P\Q):=by
      have h1:2*C0≤L*d:=(div_le_iff₀ hd).1 hlarge
      dsimp [C0] at h1
      nlinarith
    have huB:u≤g*Real.sqrt (harmMass (P\Q)):=by
      dsimp [u,g]
      rw [←Real.sqrt_mul (by positivity : 0≤2/d)]
      apply Real.sqrt_le_sqrt
      have he:L*d≤2*harmMass (P\Q):=by linarith
      calc
        L≤(2*harmMass (P\Q))/d:=(le_div_iff₀ hd).2 he
        _=(2/d)*harmMass (P\Q):=by ring
    have hband:=orlicz_band_param hA hQP (orlicz_prefix_prime (x i))
      (fun q hq=>orlicz_new_large hx i q hq) (show 100≤100 by omega) hr
    change Real.sqrt (harmMass (P\Q))*p≤16*v*a+e at hband
    have hup:u*p≤g*(16*v*a+e):=calc
      _≤(g*Real.sqrt (harmMass (P\Q)))*p:=mul_le_mul_of_nonneg_right huB hp0
      _=g*(Real.sqrt (harmMass (P\Q))*p):=by ring
      _≤_:=mul_le_mul_of_nonneg_left hband hg0.le
    have hratio:Real.log y/Real.log (x i)≤E*Real.exp (-d*L):=by
      change Real.log y/Real.log (x i)≤Real.exp (prescribedL 100)*Real.exp (-d*L)
      rw [orlicz_log_ratio (by linarith [hx i]) (by linarith),←Real.exp_add]
      apply Real.exp_le_exp.2
      change prescribedL y-L≤prescribedL 100 + -d*L
      linarith
    have hold:u*(Real.log y/Real.log (x i))≤(E/d)*u⁻¹:=calc
      _≤u*(E*Real.exp (-d*L)):=mul_le_mul_of_nonneg_left hratio hu.le
      _=E*(u*Real.exp (-d*L)):=by ring
      _≤E*((1/d)/u):=mul_le_mul_of_nonneg_left (orlicz_scalar_decay hd hL) hE.le
      _=_:=by ring
    have hb2:normalizedBelowReal A (x i)≤(288*g)*v*a+18*g*e+18*(E/d)*u⁻¹:=by
      linarith only [hb,mul_le_mul_of_nonneg_left hup (by norm_num : (0:ℝ)≤18),
        mul_le_mul_of_nonneg_left hold (by norm_num : (0:ℝ)≤18)]
    have hinv:0≤u⁻¹:=inv_nonneg.mpr hu.le
    have huv:u⁻¹≤u⁻¹*v:=by nlinarith [mul_nonneg hinv (sub_nonneg.mpr hv)]
    apply (div_le_iff₀ hv0).2
    calc
      _≤(288*g)*v*a+18*g*e+18*(E/d)*u⁻¹:=hb2
      _≤C*v*a+C*e+C*u⁻¹*v:=by
        have h1:=mul_le_mul_of_nonneg_right hC2 (show 0≤v*a by positivity)
        have h2:=mul_le_mul_of_nonneg_right hC3 he0.le
        have h3:=mul_le_mul_of_nonneg_right hC4 hinv
        have h4:=mul_le_mul_of_nonneg_left huv hC.le
        linarith only [h1,h2,h3,h4]
      _=C*(a+e/v+u⁻¹)*v:=by field_simp
  · have hb2:normalizedBelowReal A (x i)≤36*u:=by
      have h1:=mul_le_mul_of_nonneg_left hp1 (show 0≤18*u by positivity)
      have h2:=mul_le_mul_of_nonneg_left hrat (show 0≤18*u by positivity)
      linarith
    have hs:u≤H0*u⁻¹:=by
      rw [←div_eq_mul_inv]
      apply (le_div_iff₀ hu).2
      nlinarith
    have ht:normalizedBelowReal A (x i)≤C*u⁻¹:=
      hb2.trans ((mul_le_mul_of_nonneg_left hs (by norm_num)).trans
        (by have h:=mul_le_mul_of_nonneg_right hC1 (inv_nonneg.mpr hu.le); linarith))
    have hnon:0≤normalizedBelowReal A (x i):=
      prescribed_normalized_nonneg (by linarith [hx i]) A
    calc
      _≤normalizedBelowReal A (x i):=(div_le_self hnon hv)
      _≤C*u⁻¹:=ht
      _≤C*(a+e/v+u⁻¹):=mul_le_mul_of_nonneg_left
        (by linarith [div_nonneg he0.le hv0.le]) hC.le

#print axioms orlicz_global_point
end
end ESS1967
