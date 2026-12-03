import RecoveredArcExactJoin
import RecoveredArcGroup071
open FranklMaxCert FranklRecovery.ArcBox FranklRecovery.Scalar
set_option maxHeartbeats 4000000
namespace FranklRecovery.ArcData
private theorem join23node0 :Region (⟨1/2,57/100⟩:QBox) (⟨57/100,139/200⟩:QBox) .calibrated .arc :=
  exact_join_y (⟨1/2,57/100⟩:QBox) (⟨57/100,139/200⟩:QBox) (⟨57/100,253/400⟩:QBox) (⟨253/400,139/200⟩:QBox) .calibrated .arc (by decide +kernel) (by decide +kernel) RecoveredArcBatch296 RecoveredArcBatch297

theorem RecoveredArcPiece23 :piece 2 3 :=by
  change Region (⟨1/2,57/100⟩:QBox) (⟨57/100,139/200⟩:QBox) .calibrated .arc
  exact join23node0
#print axioms RecoveredArcPiece23
end FranklRecovery.ArcData
