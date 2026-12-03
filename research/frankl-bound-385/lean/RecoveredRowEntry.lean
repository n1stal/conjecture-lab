import RecoveredSplitRowGate
open Real
noncomputable section
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000
namespace FranklRecovery.Features
open FranklMaxCert Scalar
structure RowEntry where
  j:Fin 200
  a:ℕ
  b:ℕ
  row:Row

def RowEntry.check (R:RowEntry):Bool:=
  decide (R.a<R.b ∧ R.b≤192 ∧ 0≤(smoothBox R.j.val R.a R.b).lo ∧
    (smoothBox R.j.val R.a R.b).hi≤1) && splitRowGate R.j R.a R.b R.row

theorem RowEntry.sound (R:RowEntry)(h:R.check=true){x:ℝ}
    (hx:(smoothBox R.j.val R.a R.b).Mem x)(hj:cell x=R.j)(hw:0≤W x):
    rowMem R.row (features x) featureScale:=by
  unfold RowEntry.check at h
  rw [Bool.and_eq_true] at h
  have H:=of_decide_eq_true h.1
  exact splitRowGate_sound R.j R.a R.b R.row h.2 H.2.2.1 H.2.2.2 hx hj hw

#print axioms RowEntry.sound
end FranklRecovery.Features
