import RecoveredRawMonotoneRanges
open Real FranklMaxCert
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
namespace FranklRecovery.RawMonoRange
open IBox Scalar Features QBox MonoRange

def dBox (F:Flags)(X:QBox):OB:=
  let cap:=upper (mul qLog (ShortIBox.phi X))
  match ShortIBox.phi X with
  | some p => if 0<p.lo then meet cap (mul (wRange F.w X) (inv (v p))) else cap
  | none=>none
theorem sdBox (j:Fin 200)(F:Flags)(hF:coarseCheck j F=true)
    {X:QBox}{x:ℝ}(sub:xSub X (coarseBox j))(h0:0≤X.lo)(h1:X.hi≤1)(hx:X.Mem x)(w0:0≤W x):
    Sound (dBox F X) (d x):=by
  have R:=x_unit h0 h1 hx
  have C:=d_bounds R.1 R.2 w0
  have P:=ShortIBox.sphi hx h0 h1
  have B:=supper (smul sqLog P) C.1 C.2.1
  unfold dBox;split
  next p hp=>
    split
    next=>
      apply smeet B
      simpa [d,div_eq_mul_inv] using smul (wRange_sound j F hF sub hx h0 h1) (sinv (sv (P _ hp)))
    next=>exact B
  next=>intro Y h;contradiction

def ampOpt (F:Flags)(X:QBox)(r:OB):OB:=root (add (wRange F.w X)
  (mul (mul (scale 2 qLog) (ShortIBox.phi X)) (scale (58/100) (nn (sub r (ShortIBox.phi X))))))
theorem opt_sound (j:Fin 200)(F:Flags)(hF:coarseCheck j F=true)
    {X:QBox}{x z:ℝ}{R:OB}(hsub:xSub X (coarseBox j))(h0:0≤X.lo)(h1:X.hi≤1)(hx:X.Mem x)(r:Sound R z):
    Sound (ampOpt F X R) (calB x z):=by
  let p:=ShortIBox.sphi hx h0 h1
  simpa only [ampOpt,calB,Rat.cast_div,Rat.cast_ofNat] using sroot (sadd (wRange_sound j F hF hsub hx h0 h1)
    (smul (smul (sscale 2 sqLog) p) (sscale (58/100) (snn (ssub r p)))))
def ampBox (F:Flags)(X:QBox):Regime→OB
  | .base=>root (wRange F.w X)
  | .linear=>ampOpt F X (root (mul (ShortIBox.ent (unit (scale 2 (sq (v X))))) (inv L2)))
  | .calibrated=>ampOpt F X (k 1)
  | .arc=>root (sub qLog (dxRange F.dx X))
theorem samp (j:Fin 200)(F:Flags)(hF:coarseCheck j F=true)
    {X:QBox}{x:ℝ}(hsub:xSub X (coarseBox j))(h0:0≤X.lo)(h1:X.hi≤1)(hx:X.Mem x):
    Sound (ampBox F X (regime x)) (amp x):=by
  have ⟨x0,x1⟩:=x_unit h0 h1 hx
  rw [←reg_amp x0 x1]
  cases e:regime x with
  | base=>exact sroot (wRange_sound j F hF hsub hx h0 h1)
  | calibrated=>simpa [ampBox,regAmp] using opt_sound j F hF hsub h0 h1 hx (sk 1)
  | arc=>exact sroot (ssub sqLog (dxRange_sound j F hF hsub hx h0 h1))
  | linear=>
    have rr:x≤1/2:=by
      unfold regime at e
      split at e
      next=>contradiction
      next=>
        split at e
        next h=>exact h.2
        next=>split at e <;> contradiction
    have t:=sscale 2 (ssq (sv hx))
    have b:2*x^2≤1:=by nlinarith only [mul_nonneg (sub_nonneg.mpr rr) (show 0≤1/2+x by linarith)]
    have p:=sroot (smul (ShortIBox.sent (sunit (by simpa using t) (by positivity) b)) (sinv sL2))
    simpa [ampBox,regAmp,optLin,div_eq_mul_inv] using opt_sound j F hF hsub h0 h1 hx p

theorem samp_half (j:Fin 200)(F:Flags)(hF:coarseCheck j F=true)
    (X:QBox)(hsub:xSub X (coarseBox j))(h0:0≤X.lo)(h1:X.hi≤1)(hx:X.Mem (1/2)):
    Sound (ampBox F X .calibrated) (amp (1/2)):=by
  have h:=opt_sound j F hF hsub h0 h1 hx (sk 1)
  have E:calB (1/2) 1=amp (1/2):=by
    rw [←reg_amp (x:=1/2) (by norm_num) (by norm_num)]
    norm_num [regime,regAmp,calB,optLin]
    have hh:binEntropy (1/2:ℝ)=log 2:=by
      rw [show (1/2:ℝ)=2⁻¹ by ring,binEntropy_two_inv]
    rw [hh,div_self (log_pos (by norm_num:1<(2:ℝ))).ne',sqrt_one]
  simpa only [ampBox,Rat.cast_one,E] using h

theorem amp_cell (j:Fin 200)(F:Flags)(hF:coarseCheck j F=true)
    {X:QBox}{x:ℝ}(hsub:xSub X (coarseBox j))(h0:0≤X.lo)(h1:X.hi≤1)(hx:X.Mem x)
    (hj:cell x=j):Sound (ampBox F X (cellRegime j)) (amp x):=by
  have ⟨x0,x1⟩:=x_unit h0 h1 hx
  by_cases e:x=1/2
  · rw [←hj,cell_half x0 x1 e]
    subst x
    exact samp_half j F hF X hsub h0 h1 hx
  · rw [←hj,cell_regime x0 x1 e]
    exact samp j F hF hsub h0 h1 hx

def col (L:LateChoice)(F:Flags)(j:Fin 200)(X:QBox)(i:Fin 25):Option QBox:=
  if i.val=4 then dBox F X else if i.val=8 then ampBox F X (cellRegime j) else
    shortCol L j X i
theorem col_sound (L:LateChoice)(F:Flags)(j:Fin 200)(hL:L.coarseCheck j=true)(hF:coarseCheck j F=true)
    {X:QBox}{x:ℝ}(hsub:xSub X (coarseBox j))(h0:0≤X.lo)(h1:X.hi≤1)(hx:X.Mem x)(w0:0≤W x)
    (hj:cell x=j)(i:Fin 25):Sound (col L F j X i) (features x i):=by
  unfold col
  split
  · rename_i hi
    have e:i=4:=Fin.ext hi
    subst i
    exact sdBox j F hF hsub h0 h1 hx w0
  split
  · rename_i hi
    have e:i=8:=Fin.ext hi
    subst i
    exact amp_cell j F hF hsub h0 h1 hx hj
  · exact shortCol_sound L j hL h0 h1 hx w0 hj i

def rowGate (L:LateChoice)(F:Flags)(R:RowEntry):Bool:=
  let X:=smoothBox R.j.val R.a R.b
  decide (R.a<R.b ∧ R.b≤192 ∧ 0≤X.lo ∧ X.hi≤1 ∧ xSub X (coarseBox R.j)) &&
    (List.ofFn (fun i=>colPass (col L F R.j X i) (R.row i))).all id
theorem row_sound (L:LateChoice)(F:Flags)(R:RowEntry)(hL:L.coarseCheck R.j=true)
    (hF:coarseCheck R.j F=true)(h:rowGate L F R=true):R.SemValid:=by
  unfold rowGate at h
  rw [Bool.and_eq_true] at h
  have H:=of_decide_eq_true h.1
  have H2:=List.all_eq_true.mp h.2
  intro x hx hj hw i
  exact colPass_sound (col_sound L F R.j hL hF H.2.2.2.2 H.2.2.1 H.2.2.2.1 hx hw hj i)
    (H2 _ (List.mem_ofFn.mpr ⟨i,rfl⟩))

#print axioms row_sound
end FranklRecovery.RawMonoRange
