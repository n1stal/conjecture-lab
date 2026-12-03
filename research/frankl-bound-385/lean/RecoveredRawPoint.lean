import RecoveredShortLog
import RecoveredIntervalDiagonal
noncomputable section
open Real FranklMaxCert
namespace FranklRecovery.RawPoint
open Scalar IBox FranklMaxCert.Fast
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1100000
/-- Exact analytic simplification before directed rounding: two point
logarithms, including at the removable singularity a=1. -/
def dxPoint(a:ℚ):OB:=do
  let p←ShortLog.logX (1+a);let n←ShortLog.logX (1-a)
  pure (QBox.snap ShortLog.D ((scaleQ ((1-a)*(1+a)) p).plus (scaleQ ((1-a)^2) n)))
theorem dxPoint_sound (a:ℚ)(h0:0≤a)(h1:a≤1):Sound (dxPoint a) (DX a):=by
  intro B hB
  unfold dxPoint at hB
  cases ep:ShortLog.logX (1+a) with
  | none=>simp [ep] at hB
  | some P=>
    cases en:ShortLog.logX (1-a) with
    | none=>simp [ep,en] at hB
    | some N=>
      simp [ep,en] at hB;subst B
      have hp:=scaleQ_sound (q:=(1-a)*(1+a)) (ShortLog.logX_sound ep)
      have hn:=scaleQ_sound (q:=(1-a)^2) (ShortLog.logX_sound en)
      have v:=QBox.mem_snap (QBox.mem_plus hp hn) ShortLog.posD
      rw [DX_expr (by exact_mod_cast h0) (by exact_mod_cast h1)]
      unfold diagExpr
      push_cast at v
      convert v using 1
      ring

def wPoint (a:ℚ):OB:=do
  let P←ShortLog.hX (qr a);let D←dxPoint a
  pure (QBox.snap ShortLog.D ((scaleQ qi P).plus D.negQ))
theorem wPoint_sound (a:ℚ)(h0:0≤a)(h1:a≤1):Sound (wPoint a) (W a):=by
  intro B hB
  unfold wPoint at hB
  cases ep:ShortLog.hX (qr a) with
  | none=>simp [ep] at hB
  | some P=>
    cases ed:dxPoint a with
    | none=>simp [ep,ed] at hB
    | some D=>
      simp [ep,ed] at hB;subst B
      have hp:=scaleQ_sound (q:=qi) (ShortLog.hX_sound ep)
      have hd:=dxPoint_sound a h0 h1 D ed
      have v:=QBox.mem_snap (QBox.mem_plus hp (QBox.mem_negQ hd)) ShortLog.posD
      simpa only [qi_cast,qr_cast,W,sub_eq_add_neg] using v

#print axioms dxPoint_sound
#print axioms wPoint_sound
end FranklRecovery.RawPoint
