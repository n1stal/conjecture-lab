module
public import ESSUniversalHighQuotaBase

@[expose] public section
namespace ESS1967
open Finset BenkoskiErdos1974
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 600000

theorem universalQuota_ceil_bounds {P:Finset ℕ}{r:ℕ}
    (hh:0≤harmMass P):
    harmMass P+(r:ℝ)*Real.sqrt (harmMass P)≤(universalQuota P r:ℝ) ∧
      (universalQuota P r:ℝ)<harmMass P+(r:ℝ)*Real.sqrt (harmMass P)+1 := by
  exact ⟨Nat.le_ceil _,Nat.ceil_lt_add_one (by positivity)⟩

theorem universalLocalConstant_antitone : Antitone universalLocalConstant := by
  intro r s hrs
  unfold universalLocalConstant
  have he:4*(r+3)*(r+4)+1≤4*(s+3)*(s+4)+1:=by
    exact Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul_left 4 (Nat.add_le_add_right hrs 3)) (Nat.add_le_add_right hrs 4)) 1
  have hp:(2:ℝ)^(4*(r+3)*(r+4)+1)≤(2:ℝ)^(4*(s+3)*(s+4)+1):=
    pow_le_pow_right₀ (by norm_num) he
  exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hp (by norm_num))

/-- The high-quota normalized mass has a positive lower bound depending
only on the fixed offset, uniformly over every finite prime set. -/
theorem universal_high_point_lower {T r:ℕ}{P:Finset ℕ}
    (hT:100≤T)(hP:∀p∈P,p.Prime∧T<p)(hr:4≤r)
    (hh:(16*((r:ℝ)+3))^2≤harmMass P):
    universalLocalConstant r≤universalPoint P r := by
  let h:=harmMass P
  let u:=Real.sqrt h
  let k:=universalQuota P r
  let C:ℝ:=(r:ℝ)+3
  let a:=1-C/u
  have H:=universal_sqrt_large hr hh
  have hh0:1024≤h:=H.1
  have hu:16*C≤u:=H.2
  have hu2:u^2=h:=Real.sq_sqrt (by linarith)
  have hC0:0<C:=by dsimp[C];positivity
  have hu0:0<u:=lt_of_lt_of_le (mul_pos (by norm_num) hC0) hu
  have hu1:1≤u:=by dsimp[C] at hu; nlinarith [show (4:ℝ)≤r by exact_mod_cast hr]
  have hC:C≤u:=by linarith
  have ha:0≤a:=by
    dsimp[a]
    exact sub_nonneg.mpr ((div_le_one hu0).mpr hC)
  have hquota:=universalQuota_bounds hr hh
  have hklo:h+(r:ℝ)*u≤(k:ℝ):=hquota.2.1
  have hkhi:(k:ℝ)≤h+((r:ℝ)+1)*u:=hquota.2.2.1
  have hkcap:(k:ℝ)≤2*h:=hquota.2.2.2
  have hstep (i:ℕ)(hi:((i+1:ℕ):ℝ)≤(k:ℝ)):
      a*pointMass P i≤pointMass P (i+1) := by
    have hi':(i:ℝ)≤2*h:=by push_cast at hi;linarith
    have hrec:=universal_point_recurrence_lower hT hP hh0 hi'
    have haH:a*h=h-C*u:=by
      dsimp[a]
      have he:C*h=C*u^2:=by rw [hu2]
      field_simp [hu0.ne']
      nlinarith only [he]
    have haU:a*u=u-C:=by dsimp[a];field_simp [hu0.ne'] <;> ring
    have hTi:(3:ℝ)/(T:ℝ)≤3/100:=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hT)
    have htilt:a*(h+((r:ℝ)+1)*u)≤h-3/(T:ℝ):=by
      have he:a*(h+((r:ℝ)+1)*u)=a*h+((r:ℝ)+1)*(a*u):=by ring
      rw [he,haH,haU]
      dsimp[C]
      nlinarith [show (0:ℝ)≤r by positivity,mul_nonneg (show (0:ℝ)≤r by positivity) (show (0:ℝ)≤r by positivity)]
    have hcoef:a*((i+1:ℕ):ℝ)≤h-3/(T:ℝ):=
      (mul_le_mul_of_nonneg_left (hi.trans hkhi) ha).trans htilt
    apply le_of_mul_le_mul_left _ (show 0<((i+1:ℕ):ℝ) by positivity)
    calc
      _=(a*((i+1:ℕ):ℝ))*pointMass P i:=by ring
      _≤(h-3/(T:ℝ))*pointMass P i:=
        mul_le_mul_of_nonneg_right hcoef (pointMass_nonneg _ _)
      _≤_:=hrec
  obtain ⟨b,hbNear,hbMass⟩:=ess_local_seed hT (fun p hp=>(hP p hp).2) hh0
  have hb:|(b:ℝ)-h|≤3*u:=hbNear
  have hbl:h-3*u≤(b:ℝ):=by linarith [(abs_le.mp hb).1]
  have hbu:(b:ℝ)≤h+3*u:=by linarith [(abs_le.mp hb).2]
  have hrR:(4:ℝ)≤r:=by exact_mod_cast hr
  have hbk:b≤k:=by
    exact_mod_cast (show (b:ℝ)≤k by nlinarith [mul_nonneg (show 0≤(r:ℝ)-3 by linarith) hu0.le])
  let d:=k-b
  have he:b+d=k:=by dsimp[d];omega
  have hd:(d:ℝ)≤((r:ℝ)+4)*u:=by
    dsimp[d];rw [Nat.cast_sub hbk]
    linarith
  have hprop:a^d*pointMass P b≤pointMass P k:=by
    have hh':((b+d:ℕ):ℝ)≤(k:ℝ):=by rw [he]
    have hp:=interval_probability_forward (pointMass P) a 0 (k:ℝ) ha
      (fun i _ hi=>hstep i hi) b d (by positivity) hh'
    rwa [he] at hp
  have hp:(1/2:ℝ)^(4*(r+3)*(r+4)+1)≤a^d:=universal_high_power hr hu hd
  have hbM:1/(10*u)≤pointMass P b:=hbMass
  have hlow := mul_le_mul hp hbM (by positivity) (pow_nonneg ha _)
  change 1/(10*(2:ℝ)^(4*(r+3)*(r+4)+1))≤u*pointMass P k
  have hmul := mul_le_mul_of_nonneg_left (hlow.trans hprop) hu0.le
  calc
    _=u*((1/2:ℝ)^(4*(r+3)*(r+4)+1)*(1/(10*u))) := by
      rw [div_pow,one_pow]
      field_simp [hu0.ne']
      <;> ring
    _≤_:=hmul

/-- A preceding interval of at least square-root size has no less mass
per rank than the high quota. The normalized point mass is therefore ≤1. -/
theorem universal_high_point_upper {r:ℕ}{P:Finset ℕ}
    (hP:∀p∈P,p.Prime)(hr:4≤r)
    (hh:(16*((r:ℝ)+3))^2≤harmMass P):
    universalPoint P r≤1 := by
  let h:=harmMass P
  let u:=Real.sqrt h
  let k:=universalQuota P r
  let b:ℕ:=⌊u⌋₊
  have H:=universal_sqrt_large hr hh
  have hu:16*((r:ℝ)+3)≤u:=H.2
  have hu0:0≤u:=by positivity
  have hrR:(4:ℝ)≤r:=by exact_mod_cast hr
  have hb:(b:ℝ)≤u:=Nat.floor_le hu0
  have hklo:h+(r:ℝ)*u≤(k:ℝ):=(universalQuota_bounds hr hh).2.1
  have hbk:b≤k:=by
    exact_mod_cast (show (b:ℝ)≤k by nlinarith [H.1,mul_nonneg (show 0≤(r:ℝ)-1 by linarith) hu0])
  let L:=k-b
  have hL:h≤(L:ℝ):=by
    dsimp[L]
    rw [Nat.cast_sub hbk]
    nlinarith [mul_nonneg (show 0≤(r:ℝ)-1 by linarith) hu0]
  have hstep(i:ℕ)(hi:h≤(i:ℝ)):pointMass P (i+1)≤pointMass P i:=by
    have hrec:=universal_point_recurrence_upper hP i
    have hs:0<((i+1:ℕ):ℝ):=by positivity
    apply le_of_mul_le_mul_left _ hs
    exact hrec.trans (mul_le_mul_of_nonneg_right (by push_cast;linarith) (pointMass_nonneg _ _))
  have hdom (j:ℕ)(hj:j∈Icc L k):pointMass P k≤pointMass P j:=by
    have hji: j≤k:=(Finset.mem_Icc.mp hj).2
    have hlow:h≤(j:ℝ):=hL.trans (by exact_mod_cast (Finset.mem_Icc.mp hj).1)
    let d:=k-j
    have he:j+d=k:=by dsimp[d];omega
    have hp:=interval_probability_backward (pointMass P) 1 h (k:ℝ) (by norm_num)
      (fun i hi _=>by simpa using hstep i hi) j d hlow (by rw [he])
    simpa [he] using hp
  have hsum : (∑j∈Icc L k,pointMass P j)≤1:=by
    rw [pointMass_sum]
    exact universal_probability_le_one P _
  have hc:(Icc L k).card=b+1:=by
    rw [Nat.card_Icc]
    dsimp[L]
    omega
  have hlo:((b:ℝ)+1)*pointMass P k≤∑j∈Icc L k,pointMass P j:=by
    calc
      _=∑j∈Icc L k,pointMass P k:=by simp [hc]
      _≤_:=Finset.sum_le_sum hdom
  change u*pointMass P k≤1
  exact (mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one u).le (pointMass_nonneg _ _)).trans (hlo.trans hsum)

#print axioms universal_high_point_lower
#print axioms universal_high_point_upper
end
end ESS1967
