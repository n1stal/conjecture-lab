module
public import ESSOrliczLocalLow
public import Mathlib.Analysis.Complex.Exponential

@[expose] public section
namespace ESS1967
open Finset BenkoskiErdos1974
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 500000

/-- Gaussian upper decay from the exact recurrence, with no Stirling or
limit theorem. For the high-quota interval use a fixed ratio bound
for the final half of its distance above the mean. -/
theorem orlicz_high_point_gaussian {r k:ℕ}{P:Finset ℕ}
    (hP:∀p∈P,p.Prime) (hr:8≤r)
    (hh:(16*((r:ℝ)+3))^2≤harmMass P)
    (hk:harmMass P+(r:ℝ)*Real.sqrt (harmMass P)<(k:ℝ)):
    Real.sqrt (harmMass P)*pointMass P k≤Real.exp (-((r:ℝ)^2/16)):=by
  let h:=harmMass P
  let u:=Real.sqrt h
  let L:ℕ:=⌈h+(r:ℝ)/2*u⌉₊
  let k0:=universalQuota P 4
  let a:ℝ:=(r:ℝ)/(4*u)
  have H:=universal_sqrt_large (show 4≤r by omega) hh
  have hu:16*((r:ℝ)+3)≤u:=H.2
  have hrR:(8:ℝ)≤r:=by exact_mod_cast hr
  have hu0:0<u:=by linarith
  have hu1:1≤u:=by linarith
  have hh0:0≤h:=by linarith [H.1]
  have hu2:u^2=h:=Real.sq_sqrt hh0
  have ha0:0≤a:=by positivity
  have ha1:a≤1:=by
    dsimp [a]
    exact (div_le_one (by positivity)).mpr (by linarith)
  have hh4:(16*((4:ℝ)+3))^2≤harmMass P:=
    (pow_le_pow_left₀ (by positivity) (by linarith) 2).trans hh
  have hk0lo:h≤(k0:ℝ):=by
    have h0:= (universalQuota_bounds (show 4≤(4:ℕ) by omega) hh4).2.1
    change h+(4:ℝ)*u≤(k0:ℝ) at h0
    linarith
  have hLlo:h+(r:ℝ)/2*u≤(L:ℝ):=Nat.le_ceil _
  have hLhi:(L:ℝ)<h+(r:ℝ)/2*u+1:=Nat.ceil_lt_add_one (by positivity)
  have hk0L:k0≤L:=by
    unfold k0 universalQuota L
    apply Nat.ceil_mono
    have hm:=mul_le_mul_of_nonneg_right (show (4:ℝ)≤(r:ℝ)/2 by linarith) hu0.le
    change h+4*u≤h+(r:ℝ)/2*u
    linarith
  have hLk:L≤k:=by
    change h+(r:ℝ)*u<(k:ℝ) at hk
    have hrU:(r:ℝ)*u/2≥1:=by nlinarith [mul_nonneg (show 0≤(r:ℝ)-8 by linarith) (show 0≤u-1 by linarith)]
    exact_mod_cast (show (L:ℝ)≤k by linarith only [hk,hLhi,hrU])
  have hmono (s:ℕ) (hs:h≤(s:ℝ)):pointMass P (s+1)≤pointMass P s:=by
    have hrec:=universal_point_recurrence_upper hP s
    apply le_of_mul_le_mul_left _ (show 0<((s+1:ℕ):ℝ) by positivity)
    exact hrec.trans (mul_le_mul_of_nonneg_right (by push_cast;linarith) (pointMass_nonneg _ _))
  have hbase:pointMass P L≤pointMass P k0:=by
    obtain ⟨d,hd⟩:=Nat.exists_eq_add_of_le hk0L
    have hdec:∀j:ℕ,pointMass P (k0+j)≤pointMass P k0:=by
      intro j
      induction j with
      | zero=>simp
      | succ j ih=>
        have hj:h≤((k0+j:ℕ):ℝ):=hk0lo.trans (by exact_mod_cast (show k0≤k0+j by omega))
        simpa only [Nat.add_assoc] using (hmono (k0+j) hj).trans ih
    rw [hd]
    exact hdec d
  have hstart:u*pointMass P k0≤1:=universal_high_point_upper hP (r:=4) (by omega) hh4
  have hpL:u*pointMass P L≤1:=(mul_le_mul_of_nonneg_left hbase hu0.le).trans hstart
  have hcoef:h≤(h+(r:ℝ)/2*u)*(1-a):=by
    have he:(h+(r:ℝ)/2*u)*(1-a)=h+(r:ℝ)*u/4-(r:ℝ)^2/8:=by
      dsimp [a]
      rw [←hu2]
      field_simp [hu0.ne'] <;> ring
    rw [he]
    have hh:=mul_nonneg (show 0≤(r:ℝ) by positivity) (show 0≤2*u-(r:ℝ) by linarith)
    nlinarith only [hh]
  have hstep (j:ℕ):pointMass P (L+j+1)≤Real.exp (-a)*pointMass P (L+j):=by
    let s:=L+j
    have hs:h+(r:ℝ)/2*u≤((s+1:ℕ):ℝ):=
      hLlo.trans (by exact_mod_cast (show L≤s+1 by dsimp [s];omega))
    have hcoef':h≤((s+1:ℕ):ℝ)*(1-a):=
      hcoef.trans (mul_le_mul_of_nonneg_right hs (by linarith))
    have hrec:=universal_point_recurrence_upper hP s
    have hr1:pointMass P (s+1)≤(1-a)*pointMass P s:=by
      apply le_of_mul_le_mul_left _ (show 0<((s+1:ℕ):ℝ) by positivity)
      calc
        _≤h*pointMass P s:=hrec
        _≤(((s+1:ℕ):ℝ)*(1-a))*pointMass P s:=
          mul_le_mul_of_nonneg_right hcoef' (pointMass_nonneg _ _)
        _=_:=by ring
    exact hr1.trans (mul_le_mul_of_nonneg_right (Real.one_sub_le_exp_neg a)
      (pointMass_nonneg _ _))
  have hdec (d:ℕ):pointMass P (L+d)≤(Real.exp (-a))^d*pointMass P L:=by
    induction d with
    | zero=>simp
    | succ d ih=>
      calc
        _≤Real.exp (-a)*pointMass P (L+d):=by simpa only [Nat.add_assoc] using hstep d
        _≤Real.exp (-a)*((Real.exp (-a))^d*pointMass P L):=
          mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
        _=_:=by rw [pow_succ];ring
  let d:=k-L
  have hLd:L+d=k:=by dsimp [d];omega
  have hdR:(d:ℝ)≥(r:ℝ)*u/4:=by
    have hcast:(L:ℝ)+(d:ℝ)=(k:ℝ):=by exact_mod_cast hLd
    change h+(r:ℝ)*u<(k:ℝ) at hk
    have hru:(r:ℝ)*u/4≥1:=by nlinarith [mul_nonneg (show 0≤(r:ℝ)-8 by linarith) (show 0≤u-1 by linarith)]
    linarith only [hcast,hk,hLhi,hru]
  have hpow:(Real.exp (-a))^d≤Real.exp (-((r:ℝ)^2/16)):=by
    rw [←Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hm:=mul_le_mul_of_nonneg_left hdR ha0
    have he:a*((r:ℝ)*u/4)=(r:ℝ)^2/16:=by
      dsimp [a]
      field_simp [hu0.ne'] <;> ring
    rw [he] at hm
    nlinarith only [hm]
  have hpk:=hdec d
  rw [hLd] at hpk
  calc
    _≤u*((Real.exp (-a))^d*pointMass P L):=mul_le_mul_of_nonneg_left hpk hu0.le
    _=(Real.exp (-a))^d*(u*pointMass P L):=by ring
    _≤(Real.exp (-a))^d*1:=mul_le_mul_of_nonneg_left hpL (by positivity)
    _≤_:=by simpa only [mul_one] using hpow

#print axioms orlicz_high_point_gaussian
end
end ESS1967
