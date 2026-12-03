import FranklMaxLayerLog
noncomputable section
open Real FranklMaxCert
namespace FranklRecovery.ShortLog
open FranklMaxCert.Fast
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
/-- Four odd terms evaluated by one Euclidean integer division, avoiding
repeated normalization of intermediate high rational powers. -/
def D:ℕ:=10^18
def denP(t:ℚ):ℤ:=105*(t.den:ℤ)^7
def numP(t:ℚ):ℤ:=
  let a:=t.num
  let b:ℤ:=t.den
  let aa:=a*a
  let bb:=b*b
  2*a*(105*bb*bb*bb+aa*(35*bb*bb+aa*(21*bb+15*aa)))
def tick(t:ℚ):ℤ:=(numP t*(D:ℤ))/(denP t)
def localBox(t:ℚ):QBox:=⟨(tick t:ℚ)/D,((tick t:ℚ)+2)/D⟩
theorem posD:0<D:=by decide
theorem posDen(t:ℚ):0<denP t:=by
  have hb:0<(t.den:ℤ):=by exact_mod_cast Nat.pos_of_ne_zero t.den_nz
  unfold denP;positivity
theorem polynomial (t:ℚ):
    (numP t:ℚ)/(denP t:ℚ)=oddLogSum 4 t:=by
  conv_rhs=>rw [←Rat.num_div_den t]
  have hd:(t.den:ℚ)≠0:=by exact_mod_cast t.den_nz
  norm_num [numP,denP,oddLogSum,Finset.sum_range_succ]
  field_simp
  ring
theorem tick_bounds(t:ℚ):
    (tick t:ℚ)/D≤oddLogSum 4 t ∧ oddLogSum 4 t≤((tick t:ℚ)+1)/D:=by
  have hd:(0:ℚ)<denP t:=by exact_mod_cast posDen t
  have hD:0<(D:ℚ):=by exact_mod_cast posD
  have lo:(tick t:ℚ)*(denP t:ℚ)≤(numP t:ℚ)*D:=by
    exact_mod_cast (Int.ediv_mul_le (numP t*(D:ℤ)) (posDen t).ne')
  have hi:(numP t:ℚ)*D≤((tick t:ℚ)+1)*(denP t:ℚ):=by
    exact_mod_cast (Int.lt_ediv_add_one_mul_self (numP t*(D:ℤ)) (posDen t)).le
  rw [←polynomial]
  exact ⟨(div_le_div_iff₀ hD hd).mpr lo,(div_le_div_iff₀ hd hD).mpr hi⟩
theorem rem_bound {t:ℚ}(h0:0≤t)(h1:t≤1/100):
    oddLogErr 4 t≤1/(D:ℚ):=by
  have h2:t^2≤(1/100:ℚ)^2:=pow_le_pow_left₀ h0 h1 2
  have h9:t^9≤(1/100:ℚ)^9:=pow_le_pow_left₀ h0 h1 9
  have hd:0<9*(1-(1/100:ℚ)^2):=by norm_num
  have hd':9*(1-(1/100:ℚ)^2)≤9*(1-t^2):=by linarith only [h2]
  rw [show oddLogErr 4 t=2*t^9/(9*(1-t^2)) by norm_num [oddLogErr]]
  calc _ ≤ 2*(1/100:ℚ)^9/(9*(1-(1/100:ℚ)^2)):=div_le_div₀ (by positivity) (by linarith only [h9]) hd hd'
       _ ≤ _:=by decide +kernel

def chain:LayerLog.Seg:=LayerLog.product LayerLog.first LayerLog.primary
theorem chain_good:LayerLog.Good chain:=LayerLog.productGood LayerLog.firstGood LayerLog.primaryGood
def logX (x:ℚ):Option QBox:=
  if x=0 ∨ x=1 then some (QBox.exactQ 0) else
    let s:=chain x
    let t:=mantPsi s.1
    if 0<x ∧ 1≤s.1 ∧ t≤1/100 then some (QBox.snap D (s.2.plus (localBox t))) else none

theorem logX_sound {x:ℚ}{Y:QBox}(h:logX x=some Y):Y.Mem (Real.log (x:ℝ)):=by
  unfold logX at h
  split at h
  next hz=>cases h;rcases hz with rfl|rfl<;>simpa using QBox.mem_exactQ 0
  next hz=>
    let s:=chain x
    let t:=mantPsi s.1
    change (if 0<x ∧ 1≤s.1 ∧ t≤1/100 then some (QBox.snap D (s.2.plus (localBox t))) else none)=some Y at h
    split at h
    next hguard=>
      cases h
      have g:=chain_good x hguard.1
      have tk:=tick_bounds t
      have h0:0≤t:=by
        dsimp [t,mantPsi]
        exact div_nonneg (sub_nonneg.mpr hguard.2.1) (by linarith only [hguard.2.1])
      have rem:=rem_bound h0 hguard.2.2
      have m:=log_mant_bounds 4 hguard.2.1
      have lo:(localBox t).lo≤mantLogLo 4 s.1:=tk.1
      have hi:mantLogHi 4 s.1≤(localBox t).hi:=by
        change oddLogSum 4 t + oddLogErr 4 t≤((tick t:ℚ)+2)/(D:ℚ)
        exact (add_le_add tk.2 rem).trans (by ring_nf; rfl)
      have u:(localBox t).Mem (Real.log (s.1:ℝ)):=⟨(Rat.cast_le.mpr lo).trans m.1,m.2.trans (Rat.cast_le.mpr hi)⟩
      have v:=QBox.mem_snap (QBox.mem_plus g.2 u) posD
      simpa only [s,sub_add_cancel] using v
    next _=>contradiction

def hX(x:ℚ):Option QBox:=do
  let a←logX x;let b←logX (1-x)
  pure (QBox.snap D (QBox.negQ ((scaleQ x a).plus (scaleQ (1-x) b))))
theorem hX_sound {x:ℚ}{Y:QBox}(h:hX x=some Y):Y.Mem (Real.binEntropy (x:ℝ)):=by
  unfold hX at h
  cases ea:logX x with
  | none=>simp [ea] at h
  | some a=>
    cases eb:logX (1-x) with
    | none=>simp [ea,eb] at h
    | some b=>
      simp [ea,eb] at h;subst Y
      have v:=QBox.mem_snap (QBox.mem_negQ (QBox.mem_plus (scaleQ_sound (q:=x) (logX_sound ea)) (scaleQ_sound (q:=1-x) (logX_sound eb)))) posD
      convert v using 1
      simp [Real.binEntropy,Real.log_inv];ring
#print axioms logX_sound
#print axioms hX_sound
end FranklRecovery.ShortLog
