module
public import ESSUniversalHighQuotaPoint

@[expose] public section
namespace ESS1967
open Finset BenkoskiErdos1974
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 500000

/-- Low-quota point-to-tail comparison, valid even far below the mode.
A block of nearby ranks retains at least half the point mass. -/
theorem orlicz_low_point_tail {T r k:ℕ}{P:Finset ℕ}
    (hT:100≤T) (hP:∀p∈P,p.Prime∧T<p) (hr:4≤r)
    (hh:(16*((r:ℝ)+3))^2≤harmMass P)
    (hk:(k:ℝ)≤harmMass P+(r:ℝ)*Real.sqrt (harmMass P)) :
    Real.sqrt (harmMass P)*pointMass P k≤
      (8*((r:ℝ)+3))*eventProb P reciprocalBernoulli (fun S=>k≤S.card):=by
  let h:=harmMass P
  let u:=Real.sqrt h
  let C:ℝ:=(r:ℝ)+3
  let a:ℝ:=1-C/u
  let B:ℕ:=⌊u/(2*C)⌋₊
  have H:=universal_sqrt_large hr hh
  have hu:16*C≤u:=H.2
  have hh0:0≤h:=by linarith [H.1]
  have hu2:u^2=h:=Real.sq_sqrt hh0
  have hC:0<C:=by dsimp [C];positivity
  have hu0:0<u:=by linarith
  have hu1:1≤u:=by linarith [show (4:ℝ)≤r by exact_mod_cast hr]
  have ha0:0≤a:=sub_nonneg.mpr ((div_le_one hu0).mpr (by linarith))
  have hbUp:(B:ℝ)≤u/(2*C):=Nat.floor_le (by positivity)
  have hbLo:u/(4*C)≤(B:ℝ):=by
    have hb:=Nat.lt_floor_add_one (u/(2*C))
    change u/(2*C)<(B:ℝ)+1 at hb
    have hbig:2≤u/(2*C):=(le_div_iff₀ (by positivity :0<2*C)).mpr (by linarith)
    have he:u/(4*C)=u/(2*C)/2:=by ring
    rw [he]
    linarith
  have hBu:(B:ℝ)≤u:=hbUp.trans ((div_le_self hu0.le (show 1≤2*C by dsimp [C];linarith [show 0≤(r:ℝ) by positivity])))
  let U:ℝ:=h+((r:ℝ)+1)*u
  have hU:U≤2*h:=by
    dsimp [U]
    have hm:=mul_nonneg (show 0≤u-((r:ℝ)+1) by dsimp [C] at hu;linarith) hu0.le
    nlinarith only [hm,hu2]
  have hTdiv:3/(T:ℝ)≤1:=by
    have ht:(100:ℝ)≤(T:ℝ):=by exact_mod_cast hT
    exact (div_le_one (by positivity :0<(T:ℝ))).mpr (by linarith)
  have hcoef:a*U≤h-3/(T:ℝ):=by
    have he:a*U=h-2*u-C*((r:ℝ)+1):=by
      dsimp [a,U,C]
      rw [←hu2]
      field_simp [hu0.ne'] <;> ring
    rw [he]
    have hnonneg:0≤C*((r:ℝ)+1):=by positivity
    linarith
  have hstep (i:ℕ) (_hi:0≤(i:ℝ)) (hiU:((i+1:ℕ):ℝ)≤U):
      a*pointMass P i≤pointMass P (i+1):=by
    have hi2:(i:ℝ)≤2*h:=by
      have hi':(i:ℝ)≤((i+1:ℕ):ℝ):=by exact_mod_cast (Nat.le_succ i)
      exact hi'.trans (hiU.trans hU)
    have hrec:=universal_point_recurrence_lower hT hP H.1 hi2
    have hcoef':a*((i+1:ℕ):ℝ)≤h-3/(T:ℝ):=
      (mul_le_mul_of_nonneg_left hiU ha0).trans hcoef
    apply le_of_mul_le_mul_left _ (show 0<((i+1:ℕ):ℝ) by positivity)
    calc
      _=(a*((i+1:ℕ):ℝ))*pointMass P i:=by ring
      _≤_:= (mul_le_mul_of_nonneg_right hcoef' (pointMass_nonneg _ _)).trans hrec
  have hpoint (j:ℕ) (hj:j∈Icc k (k+B)):pointMass P k/2≤pointMass P j:=by
    let d:=j-k
    have hj' := Finset.mem_Icc.mp hj
    have hkd:k+d=j:=by dsimp [d];omega
    have hd:d≤B:=by dsimp [d];omega
    have hdR:(d:ℝ)≤B:=by exact_mod_cast hd
    have hdiv:((d:ℝ)*C)/u≤1/2:=by
      apply (div_le_iff₀ hu0).mpr
      have hhB:((B:ℝ)*(2*C))≤u:=(le_div_iff₀ (by positivity)).mp hbUp
      have hm:=mul_le_mul_of_nonneg_right hdR hC.le
      nlinarith only [hhB,hm]
    have hq:C/u≤1:=(div_le_one hu0).mpr (by linarith)
    have hber:=one_add_mul_le_pow (a:=-(C/u)) (show (-2:ℝ)≤ -(C/u) by linarith) d
    have hp:(1/2:ℝ)≤a^d:=by
      have he:1+(d:ℝ)*(-(C/u))≤a^d:=by simpa only [a,sub_eq_add_neg] using hber
      rw [show (d:ℝ)*(-(C/u))= -(((d:ℝ)*C)/u) by ring] at he
      linarith
    have hjU:(j:ℝ)≤U:=by
      have hjR:(j:ℝ)≤(k:ℝ)+(B:ℝ):=by exact_mod_cast hj'.2
      change (k:ℝ)≤h+(r:ℝ)*u at hk
      dsimp [U]
      linarith only [hjR,hk,hBu]
    have hforw := interval_probability_forward (pointMass P) a 0 U ha0 hstep k d
      (by positivity) (by rw [hkd];exact hjU)
    rw [hkd] at hforw
    have hm:=mul_le_mul_of_nonneg_right hp (pointMass_nonneg P k)
    linarith only [hm,hforw]
  have hsum:(∑j∈Icc k (k+B),pointMass P j)≤
      eventProb P reciprocalBernoulli (fun S=>k≤S.card):=by
    rw [pointMass_sum]
    exact eventProb_mono (fun p _=>reciprocalBernoulli_bounds p)
      (fun S _ hs=>(Finset.mem_Icc.mp hs).1)
  have hc:(Icc k (k+B)).card=B+1:=by rw [Nat.card_Icc];omega
  have hhSum:((B:ℝ)+1)*(pointMass P k/2)≤eventProb P reciprocalBernoulli (fun S=>k≤S.card):=
    (calc
      _=∑j∈Icc k (k+B),pointMass P k/2:=by simp [hc]
      _≤_:=Finset.sum_le_sum hpoint).trans hsum
  have hsmall:(u/(4*C))*(pointMass P k/2)≤eventProb P reciprocalBernoulli (fun S=>k≤S.card):=
    (mul_le_mul_of_nonneg_right (show u/(4*C)≤(B:ℝ)+1 by linarith)
      (div_nonneg (pointMass_nonneg _ _) (by norm_num))).trans hhSum
  have he:(8*C)*((u/(4*C))*(pointMass P k/2))=u*pointMass P k:=by
    field_simp [hC.ne'] <;> ring
  exact he ▸ mul_le_mul_of_nonneg_left hsmall (by positivity)

#print axioms orlicz_low_point_tail
end
end ESS1967
