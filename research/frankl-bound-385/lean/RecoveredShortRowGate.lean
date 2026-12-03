import RecoveredShortProjections
import RecoveredLateFilter
open Real FranklMaxCert
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1600000
namespace FranklRecovery.Features
open Scalar
theorem short_amp_half (X:QBox)(h0:0≤X.lo)(h1:X.hi≤1)(hx:X.Mem (1/2)):
    IBox.Sound (ShortIBox.ampBox X .calibrated) (amp (1/2)):=by
  have h:=ShortIBox.opt_sound h0 h1 hx (IBox.sk 1)
  have E:calB (1/2) 1=amp (1/2):=by
    rw [←reg_amp (x:=1/2) (by norm_num) (by norm_num)]
    norm_num [regime,regAmp,calB,optLin]
    have hh:binEntropy (1/2:ℝ)=log 2:=by
      rw [show (1/2:ℝ)=2⁻¹ by ring,binEntropy_two_inv]
    rw [hh,div_self (log_pos (by norm_num:1<(2:ℝ))).ne',sqrt_one]
  simpa only [ShortIBox.ampBox,Rat.cast_one,E] using h

theorem short_amp_cell {X:QBox}{x:ℝ}(h0:0≤X.lo)(h1:X.hi≤1)(hx:X.Mem x)
    (j:Fin 200)(hj:cell x=j):IBox.Sound (ShortIBox.ampBox X (cellRegime j)) (amp x):=by
  have ⟨x0,x1⟩:=IBox.x_unit h0 h1 hx
  by_cases he:x=1/2
  · rw [←hj,cell_half x0 x1 he]
    subst x
    exact short_amp_half X h0 h1 hx
  · rw [←hj,cell_regime x0 x1 he]
    exact ShortIBox.samp h0 h1 hx

def shortCol (L:LateChoice)(j:Fin 200)(X:QBox)(i:Fin 25):Option QBox:=
  if i.val=2 then ShortBounds.hr X else if i.val=3 then ShortIBox.phi X else
  if i.val=4 then ShortIBox.dBox X else if i.val=6 then (ShortBounds.hr X).map (L.box X) else
  if i.val=8 then ShortIBox.ampBox X (cellRegime j) else
  if i.val=23 then IBox.nn (IBox.sub IBox.L2 (ShortBounds.hr X)) else
  lateFilteredRun L j X i

theorem shortCol_sound (L:LateChoice)(j:Fin 200)(hL:L.coarseCheck j=true)
    {X:QBox}{x:ℝ}(h0:0≤X.lo)(h1:X.hi≤1)(hx:X.Mem x)(w0:0≤W x)
    (hj:cell x=j)(i:Fin 25):IBox.Sound (shortCol L j X i) (features x i):=by
  have H:IBox.Sound (ShortBounds.hr X) (binEntropy x):=fun Y e=>ShortBounds.hr_sound h0 h1 hx e
  unfold shortCol
  split
  · rename_i hi
    have e:i=2:=Fin.ext hi
    subst i;exact H
  split
  · rename_i hi
    have e:i=3:=Fin.ext hi
    subst i;exact ShortIBox.sphi hx h0 h1
  split
  · rename_i hi
    have e:i=4:=Fin.ext hi
    subst i;exact ShortIBox.sdBox h0 h1 hx w0
  split
  · rename_i hi
    have e:i=6:=Fin.ext hi
    subst i
    change IBox.Sound ((ShortBounds.hr X).map (L.box X)) (late x)
    have ⟨x0,x1⟩:=IBox.x_unit h0 h1 hx
    rw [←L.coarse_sound j hL x0 x1 hj]
    exact IBox.s_unary H (L.box X) (fun Y h=>L.box_sound hx h)
  split
  · rename_i hi
    have e:i=8:=Fin.ext hi
    subst i;exact short_amp_cell h0 h1 hx j hj
  split
  · rename_i hi
    have e:i=23:=Fin.ext hi
    subst i
    change IBox.Sound (IBox.nn (IBox.sub IBox.L2 (ShortBounds.hr X))) (log 2-binEntropy x)
    exact IBox.spos (IBox.ssub IBox.sL2 H) (sub_nonneg.mpr binEntropy_le_log_two)
  · exact lateFilteredRun_sound L j hL h0 h1 hx w0 hj i

def shortRowGate (L:LateChoice)(R:RowEntry):Bool:=
  decide (R.a<R.b ∧ R.b≤192 ∧ 0≤(smoothBox R.j.val R.a R.b).lo ∧
    (smoothBox R.j.val R.a R.b).hi≤1) &&
  (List.ofFn (fun i=>colPass (shortCol L R.j (smoothBox R.j.val R.a R.b) i) (R.row i))).all id
theorem shortRow_sound (L:LateChoice)(R:RowEntry)(hc:L.coarseCheck R.j=true)(h:shortRowGate L R=true):
    R.SemValid:=by
  unfold shortRowGate at h
  rw [Bool.and_eq_true] at h
  have H:=of_decide_eq_true h.1
  have H2:=List.all_eq_true.mp h.2
  intro x hx hj hw i
  exact colPass_sound (shortCol_sound L R.j hc H.2.2.1 H.2.2.2 hx hw hj i)
    (H2 _ (List.mem_ofFn.mpr ⟨i,rfl⟩))

#print axioms shortRow_sound
end FranklRecovery.Features
