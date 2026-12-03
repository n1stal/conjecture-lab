import RecoveredFeatureArithmetic
import RecoveredProjectionRanges
open Real Set
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 2200000
namespace FranklRecovery.Features
open FranklEntropy FranklMaxCert Scalar

def cellRegime (j:Fin 200):Regime:=
  if 114≤j.val ∧ j.val<139 then .arc else
    if 80≤j.val ∧ j.val<100 then .linear else if 100≤j.val ∧ j.val<114 then .calibrated else .base

theorem cell_strict_upper {x:ℝ}(_x0:0≤x)(_x1:x≤1)(he:x≠139/200)(hJ:(cell x).val<199):
    x<((cell x).val+1:ℕ)/200:=by
  have H:(cell x).val=min 199 (⌊200*x⌋₊):=by simp [cell,he]
  have hN:⌊200*x⌋₊<199:=by
    by_contra! hn
    rw [H,min_eq_left hn] at hJ
    omega
  rw [H,min_eq_right hN.le]
  push_cast
  have L:=Nat.lt_floor_add_one (200*x)
  linarith only [L]

theorem cell_half {x:ℝ}(x0:0≤x)(x1:x≤1)(hx:x=1/2):
    cellRegime (cell x)=.calibrated:=by
  subst x
  unfold cellRegime cell
  norm_num

theorem cell_regime {x:ℝ}(x0:0≤x)(x1:x≤1)(hhalf:x≠1/2):
    cellRegime (cell x)=regime x:=by
  by_cases e:x=139/200
  · subst x
    norm_num [cell,cellRegime,regime]
  let j:=cell x
  have hb:=cell_bounds x0 x1
  change (j.val:ℝ)/200≤x ∧ x≤((j.val+1:ℕ):ℝ)/200 at hb
  have lo(k:ℕ)(hk:k≤j.val):(k:ℝ)/200≤x:=
    (div_le_div_of_nonneg_right (by exact_mod_cast hk) (by norm_num)).trans hb.1
  have hi(k:ℕ)(hk:j.val<k)(hk':k≤199):x<(k:ℝ)/200:=by
    have hh:=cell_strict_upper x0 x1 e (lt_of_lt_of_le hk hk')
    exact hh.trans_le (div_le_div_of_nonneg_right (by exact_mod_cast hk) (by norm_num))
  change cellRegime j=regime x
  unfold cellRegime regime
  by_cases h1:114≤j.val ∧ j.val<139
  · have xL:57/100≤x:=by linarith only [lo 114 h1.1]
    have xU:x≤139/200:=by linarith only [hi 139 h1.2 (by decide)]
    simp [h1,xL,xU]
  · by_cases h2:80≤j.val ∧ j.val<100
    · have xL:2/5≤x:=by linarith only [lo 80 h2.1]
      have xU:x<1/2:=by linarith only [hi 100 h2.2 (by decide)]
      have hh:¬ (57/100≤x ∧ x≤139/200):=by intro h;linarith only [h.1,xU]
      rw [ite_eq_right h1,ite_eq_left h2,ite_eq_right hh,ite_eq_left ⟨xL,xU.le⟩]
    · by_cases h3:100≤j.val ∧ j.val<114
      · have xL:1/2<x:=lt_of_le_of_ne (by linarith only [lo 100 h3.1]) (Ne.symm hhalf)
        have xU:x<57/100:=by linarith only [hi 114 h3.2 (by decide)]
        have hh:¬ (57/100≤x ∧ x≤139/200):=by intro h;linarith only [h.1,xU]
        have hh2:¬ (2/5≤x ∧ x≤1/2):=by intro h;linarith only [h.2,xL]
        have xx:x≤67/100:=by linarith only [xU]
        rw [ite_eq_right h1,ite_eq_right h2,ite_eq_left h3,ite_eq_right hh,ite_eq_right hh2,ite_eq_left ⟨xL,xx⟩]
      · by_cases h4:j.val<80
        · have xu:x<2/5:=by linarith only [hi 80 h4 (by decide)]
          have ha:¬57/100≤x:=by linarith only [xu]
          have hb:¬2/5≤x:=not_le.mpr xu
          have hc:¬1/2<x:=by linarith only [xu]
          rw [ite_eq_right h1,ite_eq_right h2,ite_eq_right h3]
          rw [ite_eq_right (fun h=>ha h.1),ite_eq_right (fun h=>hb h.1),ite_eq_right (fun h=>hc h.1)]
        · have h5:139≤j.val:=by omega
          have xl:139/200<x:=lt_of_le_of_ne (lo 139 h5) (Ne.symm e)
          have ha:¬x≤139/200:=not_le.mpr xl
          have hb:¬x≤1/2:=by linarith only [xl]
          have hc:¬x≤67/100:=by linarith only [xl]
          rw [ite_eq_right h1,ite_eq_right h2,ite_eq_right h3]
          rw [ite_eq_right (fun h=>ha h.2),ite_eq_right (fun h=>hb h.2),ite_eq_right (fun h=>hc h.2)]

def runFeature (j:Fin 200)(X:QBox):Option Row:=do
  let H←Bounds.hr X
  let L←IBox.L2
  let P←IBox.phi X
  let D←IBox.dBox X
  let B←IBox.ampBox X (cellRegime j)
  let K←IBox.kb X (cellRegime j)
  pure (fun i=>boxToInt (featureBoxes X H L P D B K j i))

theorem amp_calibrated_half (X:QBox)(h0:0≤X.lo)(h1:X.hi≤1)(hx:X.Mem (1/2)):
    IBox.Sound (IBox.ampBox X .calibrated) (amp (1/2)):=by
  have h:=IBox.opt_sound h0 h1 hx (IBox.sk 1)
  have E:calB (1/2) 1=amp (1/2):=by
    rw [←reg_amp (x:=1/2) (by norm_num) (by norm_num)]
    norm_num [regime,regAmp,calB,optLin]
    have hh:binEntropy (1/2:ℝ)=log 2:=by
      rw [show (1/2:ℝ)=2⁻¹ by ring,binEntropy_two_inv]
    rw [hh,div_self (log_pos (by norm_num:1<(2:ℝ))).ne',sqrt_one]
  simpa only [IBox.ampBox,Rat.cast_one,E] using h

theorem k_calibrated_half (X:QBox)(hx:X.Mem (1/2)):
    IBox.Sound (IBox.kb X .calibrated) (kArc (1/2)):=by
  have E:kArc (1/2)=0:=by
    rw [←reg_k (x:=1/2) (by norm_num)]
    norm_num [regime,regK]
  rw [E]
  simpa [IBox.kb] using IBox.ssub (IBox.sv hx) (IBox.sk (1/2))

theorem runFeature_sound {X:QBox}{x:ℝ}(h0:0≤X.lo)(h1:X.hi≤1)(hx:X.Mem x)
    (w0:0≤W x)(j:Fin 200)(hj:cell x=j)(R:Row)(h:runFeature j X=some R):
    rowMem R (features x) featureScale:=by
  have ⟨x0,x1⟩:=IBox.x_unit h0 h1 hx
  have hB:IBox.Sound (IBox.ampBox X (cellRegime j)) (amp x):=by
    by_cases he:x=1/2
    · rw [←hj,cell_half x0 x1 he]
      subst x
      exact amp_calibrated_half X h0 h1 hx
    · rw [←hj,cell_regime x0 x1 he]
      exact IBox.samp h0 h1 hx
  have hK:IBox.Sound (IBox.kb X (cellRegime j)) (kArc x):=by
    by_cases he:x=1/2
    · rw [←hj,cell_half x0 x1 he]
      subst x
      exact k_calibrated_half X hx
    · rw [←hj,cell_regime x0 x1 he]
      exact IBox.skb hx x0
  unfold runFeature at h
  cases eh:Bounds.hr X with
  | none => simp [eh] at h
  | some H =>
    cases el:IBox.L2 with
    | none=>simp [eh,el] at h
    | some L=>
      cases ep:IBox.phi X with
      | none=>simp [eh,el,ep] at h
      | some P=>
        cases ed:IBox.dBox X with
        | none=>simp [eh,el,ep,ed] at h
        | some D=>
          cases eb:IBox.ampBox X (cellRegime j) with
          | none=>simp [eh,el,ep,ed,eb] at h
          | some B=>
            cases ek:IBox.kb X (cellRegime j) with
            | none=>simp [eh,el,ep,ed,eb,ek] at h
            | some K=>
              simp [eh,el,ep,ed,eb,ek] at h
              subst R
              intro i
              exact boxToInt_sound (featureBoxes_sound j hj hx
                (Bounds.hr_sound h0 h1 hx eh) (IBox.sL2 _ el)
                (IBox.sphi hx h0 h1 _ ep) (IBox.sdBox h0 h1 hx w0 _ ed)
                (hB _ eb) (hK _ ek) i)

#print axioms runFeature_sound
end FranklRecovery.Features
