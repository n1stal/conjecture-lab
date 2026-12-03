import FranklMaxLogAnchors
import FranklMaxSqrtBox
namespace FranklMaxCert.Fast

set_option maxHeartbeats 1800000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

def pickAnchor (q:ℚ): Fin 65:=⟨min 63 (Int.floor ((q-1)*64)).toNat, by omega⟩
def anchor64:Fin 65:=⟨64,by decide⟩

def scaleQ (q:ℚ)(A:QBox):QBox:=
  if 0≤q then ⟨q*A.lo,q*A.hi⟩ else ⟨q*A.hi,q*A.lo⟩
theorem scaleQ_sound {q:ℚ}{A:QBox}{a:ℝ}(h:A.Mem a):
    (scaleQ q A).Mem ((q:ℝ)*a):=by
  by_cases hq:0≤q
  · simp only [scaleQ,hq,ite_true,QBox.Mem,Rat.cast_mul]
    have z:(0:ℝ)≤q:=by exact_mod_cast hq
    exact ⟨mul_le_mul_of_nonneg_left h.1 z,mul_le_mul_of_nonneg_left h.2 z⟩
  · simp only [scaleQ,hq,ite_false,QBox.Mem,Rat.cast_mul]
    have z:(q:ℝ)≤0:=by exact_mod_cast (le_of_not_ge hq)
    exact ⟨mul_le_mul_of_nonpos_left h.2 z,mul_le_mul_of_nonpos_left h.1 z⟩

def anchorSplit (x:ℚ)(e:ℤ)(j:Fin 65):ℚ:=x/((2:ℚ)^e*anchor j)
def snapRat (x:ℚ):QBox:=QBox.snap scale (QBox.exactQ x)
def tailBox (A:QBox):QBox := ⟨mantLogLo 11 A.lo,mantLogHi 11 A.hi⟩
def fastLog (x:ℚ):Option QBox:=
  if x=0 then some (QBox.exactQ 0) else
  let e:=expGuess x
  let j:=pickAnchor (x/2^e)
  let z:=snapRat (anchorSplit x e j)
  if 0<x ∧ 1≤z.lo then
    some (QBox.snap scale (QBox.plus (QBox.plus (anchorBox j) (scaleQ e (anchorBox anchor64))) (tailBox z)))
  else none

theorem fastLog_sound {x:ℚ}{Y:QBox}(hy:fastLog x=some Y):Y.Mem (Real.log (x:ℝ)):=by
  have hD:0<scale:=by decide
  by_cases hx:x=0
  · subst x;simp [fastLog] at hy
    subst Y;simpa using QBox.mem_exactQ 0
  let e:=expGuess x
  let j:=pickAnchor (x/2^e)
  let u:=anchorSplit x e j
  let z:=snapRat u
  simp only [fastLog,hx,ite_false] at hy
  change (if 0<x ∧ 1≤z.lo then some (QBox.snap scale (QBox.plus (QBox.plus (anchorBox j) (scaleQ e (anchorBox anchor64))) (tailBox z))) else none)=some Y at hy
  split at hy
  next cond=>
    cases hy
    have uz:z.Mem (u:ℝ):=QBox.mem_snap (QBox.mem_exactQ u) hD
    have zl:0<(z.lo:ℝ):=by exact_mod_cast (zero_lt_one.trans_le cond.2)
    have zu:1≤z.hi:=by
      have hreal:(1:ℝ)≤(z.hi:ℝ):=((by exact_mod_cast cond.2):(1:ℝ)≤(z.lo:ℝ)).trans (uz.1.trans uz.2)
      exact_mod_cast hreal
    have bL:=log_mant_bounds 11 cond.2
    have bU:=log_mant_bounds 11 zu
    have bu:(tailBox z).Mem (Real.log (u:ℝ)):=⟨bL.1.trans (Real.log_le_log zl uz.1),(Real.log_le_log (zl.trans_le uz.1) uz.2).trans bU.2⟩
    have hh:=QBox.mem_snap (QBox.mem_plus (QBox.mem_plus (aValid j) (scaleQ_sound (q:=(e:ℚ)) (aValid anchor64))) bu) hD
    have ax:0<(anchor j:ℝ):=by unfold anchor;push_cast;positivity
    have ux:0<(u:ℝ):=zl.trans_le uz.1
    have he:(x:ℝ)=((anchor j:ℝ)*(2:ℝ)^e)*(u:ℝ):=by
      dsimp only [u,anchorSplit];push_cast;field_simp [ax.ne',(zpow_pos (by norm_num : (0:ℝ)<2) e).ne']
    rw [he,Real.log_mul (mul_pos ax (zpow_pos (by norm_num) e)).ne' ux.ne',Real.log_mul ax.ne' (zpow_pos (by norm_num) e).ne',Real.log_zpow]
    simpa only [show (anchor anchor64:ℚ)=2 by decide +kernel,Rat.cast_intCast,Rat.cast_ofNat] using hh
  next => contradiction

def hBox (x:ℚ):Option QBox:=do
  let a←fastLog x;let b←fastLog (1-x)
  pure (QBox.snap scale (QBox.negQ (QBox.plus (scaleQ x a) (scaleQ (1-x) b))))

theorem hBox_sound {x:ℚ}{Y:QBox}(hy:hBox x=some Y):Y.Mem (Real.binEntropy (x:ℝ)):=by
  unfold hBox at hy
  cases ea:fastLog x with
  | none=>simp [ea] at hy
  | some a=>
    cases eb:fastLog (1-x) with
    | none=>simp [ea,eb] at hy
    | some b=>
      simp [ea,eb] at hy;subst Y
      have h:=QBox.mem_snap (QBox.mem_negQ (QBox.mem_plus (scaleQ_sound (q:=x) (fastLog_sound ea)) (scaleQ_sound (q:=1-x) (fastLog_sound eb)))) (show 0<scale by decide)
      convert h using 1
      simp [Real.binEntropy, Real.log_inv];ring
#print axioms fastLog_sound
#print axioms hBox_sound
end FranklMaxCert.Fast
