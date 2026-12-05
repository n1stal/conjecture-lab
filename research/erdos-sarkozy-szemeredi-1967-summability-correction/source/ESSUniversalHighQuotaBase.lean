module
public import ESSPrescribedLocalStep
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Order.Ring.Pow

@[expose] public section
namespace ESS1967
open Finset BenkoskiErdos1974
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 500000

/-- Actual high-count threshold and normalized probability on one prime set. -/
def universalQuota (P:Finset ℕ)(r:ℕ):ℕ :=
  ⌈harmMass P+(r:ℝ)*Real.sqrt (harmMass P)⌉₊

def universalPoint (P:Finset ℕ)(r:ℕ):ℝ :=
  Real.sqrt (harmMass P)*pointMass P (universalQuota P r)

def universalLocalConstant (r:ℕ):ℝ :=
  1/(10*(2:ℝ)^(4*(r+3)*(r+4)+1))

lemma universalLocalConstant_pos (r:ℕ):0<universalLocalConstant r:=by
  unfold universalLocalConstant
  positivity

lemma universal_sqrt_large {P:Finset ℕ}{r:ℕ}
    (hr:4≤r)(hh:(16*((r:ℝ)+3))^2≤harmMass P):
    1024≤harmMass P ∧ 16*((r:ℝ)+3)≤Real.sqrt (harmMass P) := by
  have hrR:(4:ℝ)≤r:=by exact_mod_cast hr
  have h0:0≤harmMass P:=(sq_nonneg _).trans hh
  have hu:16*((r:ℝ)+3)≤Real.sqrt (harmMass P):=
    (Real.le_sqrt (by positivity) h0).mpr hh
  have hsq: (32:ℝ)^2≤(16*((r:ℝ)+3))^2:=
    pow_le_pow_left₀ (by norm_num) (by linarith) 2
  norm_num at hsq
  exact ⟨hsq.trans hh,hu⟩

theorem universalQuota_bounds {P:Finset ℕ}{r:ℕ}
    (hr:4≤r)(hh:(16*((r:ℝ)+3))^2≤harmMass P):
    0<universalQuota P r ∧
      harmMass P+(r:ℝ)*Real.sqrt (harmMass P)≤(universalQuota P r:ℝ) ∧
      (universalQuota P r:ℝ)≤harmMass P+((r:ℝ)+1)*Real.sqrt (harmMass P) ∧
      (universalQuota P r:ℝ)≤2*harmMass P := by
  let h:=harmMass P
  let u:=Real.sqrt h
  have H:=universal_sqrt_large hr hh
  have h0:0≤h:=by linarith [H.1]
  have hu2:u^2=h:=Real.sq_sqrt h0
  have hu:16*((r:ℝ)+3)≤u:=H.2
  have hrR:(4:ℝ)≤r:=by exact_mod_cast hr
  have hu1:1≤u:=by linarith
  have hceil:h+(r:ℝ)*u≤(universalQuota P r:ℝ):=Nat.le_ceil _
  have hceilu:(universalQuota P r:ℝ)<h+(r:ℝ)*u+1:=
    Nat.ceil_lt_add_one (by positivity)
  have hhi:(universalQuota P r:ℝ)≤h+((r:ℝ)+1)*u:=by linarith
  have hpos:0<universalQuota P r:=by
    have hh':(0:ℝ)<universalQuota P r:=by
      have h':1024≤h:=H.1
      nlinarith [mul_nonneg (show (0:ℝ)≤r by positivity) (show 0≤u by linarith)]
    exact_mod_cast hh'
  have hU:((r:ℝ)+1)*u≤h:=by
    nlinarith [mul_nonneg (show 0≤u-((r:ℝ)+1) by linarith) (show 0≤u by linarith)]
  exact ⟨hpos,hceil,hhi,by linarith⟩

theorem universal_point_recurrence_upper {P:Finset ℕ}
    (hP:∀p∈P,p.Prime)(s:ℕ):
    ((s+1:ℕ):ℝ)*pointMass P (s+1)≤harmMass P*pointMass P s := by
  let Z:=primeEulerProduct P
  have hZ:0<Z:=by dsimp[Z,primeEulerProduct];exact Finset.prod_pos (fun _ _=>by positivity)
  have hEq(j:ℕ):Z*pointMass P j=elemWeight P j:=ess_weighted_count hP j
  apply le_of_mul_le_mul_left _ hZ
  calc
    _=((s+1:ℕ):ℝ)*(Z*pointMass P (s+1)):=by ring
    _=((s+1:ℕ):ℝ)*elemWeight P (s+1):=by rw [hEq]
    _≤harmMass P*elemWeight P s:=elemWeight_succ_upper P s
    _=_:=by rw [←hEq];ring

theorem universal_point_recurrence_lower {T s:ℕ}{P:Finset ℕ}
    (hT:100≤T)(hP:∀p∈P,p.Prime∧T<p)(hh:1024≤harmMass P)
    (hs:(s:ℝ)≤2*harmMass P):
    (harmMass P-3/(T:ℝ))*pointMass P s≤((s+1:ℕ):ℝ)*pointMass P (s+1) := by
  let Z:=primeEulerProduct P
  have hZ:0<Z:=by dsimp[Z,primeEulerProduct];exact Finset.prod_pos (fun _ _=>by positivity)
  have hEq(j:ℕ):Z*pointMass P j=elemWeight P j:=
    ess_weighted_count (fun p hp=>(hP p hp).1) j
  apply le_of_mul_le_mul_left _ hZ
  calc
    _=(harmMass P-3/(T:ℝ))*(Z*pointMass P s):=by ring
    _=(harmMass P-3/(T:ℝ))*elemWeight P s:=by rw [hEq]
    _≤((s+1:ℕ):ℝ)*elemWeight P (s+1):=
      elemWeight_succ_refined hT hh hs (fun p hp=>(hP p hp).2)
    _=_:=by rw [←hEq];ring

theorem universal_probability_le_one (P:Finset ℕ)(E:Finset ℕ→Prop):
    eventProb P reciprocalBernoulli E≤1 := by
  rw [←eventProb_univ P reciprocalBernoulli]
  exact eventProb_mono (fun p _=>reciprocalBernoulli_bounds p) (fun _ _ _=>True.intro)

/-- Elementary block Bernoulli inequality with variable offset. -/
theorem universal_high_power {u:ℝ}{r d:ℕ}
    (hr:4≤r)(hu:16*((r:ℝ)+3)≤u)(hd:(d:ℝ)≤((r:ℝ)+4)*u):
    (1/2:ℝ)^(4*(r+3)*(r+4)+1)≤(1-((r:ℝ)+3)/u)^d := by
  let C:ℝ:=(r:ℝ)+3
  let E:ℕ:=4*(r+3)*(r+4)+1
  let a:ℝ:=1-C/u
  have hC:0<C:=by dsimp[C];positivity
  have hu0:0<u:=by dsimp[C] at hC hu;linarith
  have hcU:C≤u:=by dsimp[C];linarith
  have ha0:0≤a:=by
    dsimp[a]
    exact sub_nonneg.mpr ((div_le_one hu0).mpr hcU)
  have ha1:a≤1:=by dsimp[a];linarith [show 0≤C/u by positivity]
  let b:ℕ:=⌊u/(2*C)⌋₊
  have hb1:(b:ℝ)≤u/(2*C):=Nat.floor_le (by positivity)
  have hb2:u/(2*C)<(b:ℝ)+1:=Nat.lt_floor_add_one _
  have hbig:2≤u/(2*C):=by
    apply (le_div_iff₀ (by positivity : 0<2*C)).mpr
    dsimp[C]
    linarith
  have hb3:u/(4*C)≤(b:ℝ):=by
    have he:u/(4*C)=u/(2*C)/2:=by ring
    rw [he]
    linarith
  have hb: u≤(b:ℝ)*(4*C):=(div_le_iff₀ (by positivity)).mp hb3
  have hdB : d≤b*E:=by
    have h1:=mul_le_mul_of_nonneg_right hb (show (0:ℝ)≤(r:ℝ)+4 by positivity)
    have h2:(d:ℝ)≤(b:ℝ)*(E:ℝ):=by
      dsimp[E,C] at *
      push_cast
      nlinarith [show (0:ℝ)≤b by positivity]
    exact_mod_cast h2
  have hq : ((b:ℝ)*C)/u≤1/2 := by
    apply (div_le_iff₀ hu0).mpr
    have h:= (le_div_iff₀ (show 0<2*C by positivity)).mp hb1
    nlinarith only [h]
  have hz : (-2:ℝ)≤ -(C/u):=by
    linarith [(div_le_one hu0).mpr hcU]
  have hber:=one_add_mul_le_pow (a:=-(C/u)) hz b
  have hpow:(1/2:ℝ)≤a^b:=by
    have he:1+(b:ℝ)*(-(C/u))≤a^b:=by simpa only [a,sub_eq_add_neg] using hber
    have heq:(b:ℝ)*(-(C/u))=-(((b:ℝ)*C)/u):=by ring
    rw [heq] at he
    linarith
  change (1/2:ℝ)^E≤a^d
  calc
    _≤(a^b)^E:=pow_le_pow_left₀ (by norm_num) hpow E
    _=a^(b*E):=(pow_mul _ _ _).symm
    _≤a^d:=by
      obtain ⟨e,he⟩:=Nat.exists_eq_add_of_le hdB
      rw [he,pow_add]
      exact mul_le_of_le_one_right (pow_nonneg ha0 _) (pow_le_one₀ ha0 ha1)

#print axioms universalQuota_bounds
#print axioms universal_high_power
end
end ESS1967
