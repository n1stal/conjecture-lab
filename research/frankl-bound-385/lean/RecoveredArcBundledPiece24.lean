import RecoveredArcExactJoin
import RecoveredArcGroup072
open FranklMaxCert FranklRecovery.ArcBox FranklRecovery.Scalar
set_option maxHeartbeats 4000000
namespace FranklRecovery.ArcData
private theorem join24node0 :Region (⟨1/2,57/100⟩:QBox) (⟨139/200,157/200⟩:QBox) .calibrated .base :=
  exact_join_y (⟨1/2,57/100⟩:QBox) (⟨139/200,157/200⟩:QBox) (⟨139/200,37/50⟩:QBox) (⟨37/50,157/200⟩:QBox) .calibrated .base (by decide +kernel) (by decide +kernel) RecoveredArcBatch298 RecoveredArcBatch299

private theorem join24node1 :Region (⟨1/2,57/100⟩:QBox) (⟨139/200,7/8⟩:QBox) .calibrated .base :=
  exact_join_y (⟨1/2,57/100⟩:QBox) (⟨139/200,7/8⟩:QBox) (⟨139/200,157/200⟩:QBox) (⟨157/200,7/8⟩:QBox) .calibrated .base (by decide +kernel) (by decide +kernel) join24node0 RecoveredArcBatch300

theorem RecoveredArcPiece24 :piece 2 4 :=by
  change Region (⟨1/2,57/100⟩:QBox) (⟨139/200,7/8⟩:QBox) .calibrated .base
  exact join24node1
#print axioms RecoveredArcPiece24
end FranklRecovery.ArcData
