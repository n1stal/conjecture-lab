module
public import F19Proof.RotatedPrecision
public import Mathlib.Tactic.IntervalCases
@[expose] public section
namespace F19
noncomputable section
open Finset Real
open scoped BigOperators
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 600000

def packetCoef:ℝ:=2*((141421:ℝ)/100000)*(9998/10001)
def packetB:ℝ:=(sValue^2-sValue⁻¹^2)^2/4

theorem packetCoef_pos:0<packetCoef:=by norm_num[packetCoef]
theorem packetB_nonneg:0≤packetB:=by unfold packetB; positivity

theorem Cp_lower (t:ℝ):packetCoef*Ls^3*sinePower t≤Cpacket t^3:=by
  have h1 : 0≤packetCoef*Ls^3*sinePower t :=
    mul_nonneg (mul_nonneg packetCoef_pos.le (pow_nonneg Ls_pos.le _)) (Real.sqrt_nonneg _)
  have h2 : 0≤Cpacket t^3:=pow_nonneg (Cpacket_nonneg _) _
  apply (pow_le_pow_iff_left₀ h1 h2 (by decide:4≠0)).mp
  have hp : Cpacket t^4=1+packetB*Real.sin t^2:=by
    unfold Cpacket packetB
    rw [fourthRoot_pow4 _ (by positivity)]
    ring
  have hs : sinePower t^4=Real.sin t^6:=by
    unfold sinePower
    rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt (pow_nonneg (abs_nonneg _) _)]
    rw [←pow_mul,show (3*2:ℕ)=2*3 by decide,pow_mul,sq_abs,←pow_mul]
  have hcoef : packetCoef^4*Ls^12≤packetB^3:=by norm_num[packetCoef,Ls,packetB,sValue]
  calc
    _=packetCoef^4*Ls^12*Real.sin t^6:=by rw [mul_pow,mul_pow,hs]; ring
    _≤packetB^3*Real.sin t^6:=mul_le_mul_of_nonneg_right hcoef (by positivity)
    _=(packetB*Real.sin t^2)^3:=by ring
    _≤(1+packetB*Real.sin t^2)^3 :=
      pow_le_pow_left₀ (mul_nonneg packetB_nonneg (sq_nonneg _)) (by linarith) _
    _=_:=by rw [←hp,←pow_mul,←pow_mul] <;> norm_num

def sineCertNat (k:ℕ):ℕ:=
  if k=1∨k=11 then 13166 else if k=2∨k=10 then 35354 else
  if k=3∨k=9 then 59459 else if k=4∨k=8 then 80591 else
  if k=5∨k=7 then 94931 else if k=6 then 100000 else 0

theorem sineCert_lower (k:ℕ)(hk:0<k)(h12:k<12):
    (sineCertNat k:ℝ)/100000≤sinePower ((k:ℝ)*Real.pi/12):=by
  interval_cases k <;> norm_num [sineCertNat]
  · convert sin1_cert.le using 1 <;> norm_num [sineCertNat]
  · rw [show (2:ℝ)*Real.pi/12=Real.pi/6 by ring]
    convert sin2_cert.le using 1 <;> norm_num [sineCertNat]
  · rw [show (3:ℝ)*Real.pi/12=Real.pi/4 by ring]
    convert sin3_cert.le using 1 <;> norm_num [sineCertNat]
  · rw [show (4:ℝ)*Real.pi/12=Real.pi/3 by ring]
    convert sin4_cert.le using 1 <;> norm_num [sineCertNat]
  · convert sin5_cert.le using 1 <;> norm_num [sineCertNat]
  · rw [show (6:ℝ)*Real.pi/12=Real.pi/2 by ring,sinePower_half_pi]
  · rw [show (7:ℝ)*Real.pi/12=Real.pi-(5*Real.pi/12) by ring,sinePower_pi_sub]
    convert sin5_cert.le using 1 <;> norm_num [sineCertNat]
  · rw [show (8:ℝ)*Real.pi/12=Real.pi-Real.pi/3 by ring,sinePower_pi_sub]
    convert sin4_cert.le using 1 <;> norm_num [sineCertNat]
  · rw [show (9:ℝ)*Real.pi/12=Real.pi-Real.pi/4 by ring,sinePower_pi_sub]
    convert sin3_cert.le using 1 <;> norm_num [sineCertNat]
  · rw [show (10:ℝ)*Real.pi/12=Real.pi-Real.pi/6 by ring,sinePower_pi_sub]
    convert sin2_cert.le using 1 <;> norm_num [sineCertNat]
  · rw [show (11:ℝ)*Real.pi/12=Real.pi-Real.pi/12 by ring,sinePower_pi_sub]
    convert sin1_cert.le using 1 <;> norm_num [sineCertNat]

abbrev PIndex:=Fin 12×Fin 12
def upperPairs:Finset PIndex:=univ.filter fun p=>p.1≤p.2
def pairCert (p:PIndex):ℕ:=if p.1<p.2 then sineCertNat (p.2.val-p.1.val) else 0
def pairW (p:PIndex):ℝ:=if p.1<p.2 then (4/Real.pi)*Cpacket (angle p.2-angle p.1)^3 else 0

theorem pairCert_sum:(∑ p∈upperPairs,pairCert p)=4002012:=by decide

theorem upperPairs_card_le:upperPairs.card≤144:=by
  unfold upperPairs
  have h:=Finset.card_filter_le (univ:Finset PIndex) (fun p=>p.1≤p.2)
  norm_num at h
  exact h

theorem pairW_lower (p:PIndex):
    (4/Real.pi)*packetCoef*Ls^3*((pairCert p:ℝ)/100000)≤pairW p:=by
  by_cases hp:p.1<p.2
  · have hsub:0<p.2.val-p.1.val:=by
      have hh: p.1.val<p.2.val:=hp
      omega
    have hbound:p.2.val-p.1.val<12:=by omega
    have he:angle p.2-angle p.1=((p.2.val-p.1.val:ℕ):ℝ)*Real.pi/12:=by
      unfold angle
      rw [Nat.cast_sub (le_of_lt hp)]
      ring
    have hs:=sineCert_lower _ hsub hbound
    rw [←he] at hs
    have hc:=Cp_lower (angle p.2-angle p.1)
    unfold pairCert pairW
    simp [hp]
    calc
      _=(4/Real.pi)*(packetCoef*Ls^3*((sineCertNat (p.2.val-p.1.val):ℝ)/100000)):=by ring
      _≤(4/Real.pi)*(packetCoef*Ls^3*sinePower (angle p.2-angle p.1)):=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hs (mul_nonneg packetCoef_pos.le (pow_nonneg Ls_pos.le _)))
          (by positivity)
      _≤_:=mul_le_mul_of_nonneg_left hc (by positivity)
  · simp [pairW,pairCert,hp]

/-- The exact finite trigonometric certificate supplies a strictly positive
margin even after dropping every diagonal Wigner contribution. -/
theorem scalar_pair_margin:144*Ls^3<∑ p∈upperPairs,pairW p:=by
  have hsum := Finset.sum_le_sum (s:=upperPairs) (fun p hp=>pairW_lower p)
  have he : (∑ p∈upperPairs,(4/Real.pi)*packetCoef*Ls^3*((pairCert p:ℝ)/100000))=
      ((4/Real.pi)*packetCoef*Ls^3)*((4002012:ℝ)/100000):=by
    rw [←Finset.mul_sum,←Finset.sum_div]
    congr 1
    congr 1
    exact_mod_cast pairCert_sum
  rw [he] at hsum
  apply lt_of_lt_of_le _ hsum
  have hstrict : (144:ℝ)*Real.pi < 4*packetCoef*((4002012:ℝ)/100000):=by
    unfold packetCoef
    linarith [pi_lt_22_7]
  have hdiv : (144:ℝ)<(4*packetCoef*((4002012:ℝ)/100000))/Real.pi :=
    (lt_div_iff₀ Real.pi_pos).2 hstrict
  have hm := mul_lt_mul_of_pos_right hdiv (pow_pos Ls_pos 3)
  convert hm using 1 <;> ring

end
end F19
