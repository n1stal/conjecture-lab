import RecoveredArcExactJoin
import RecoveredArcGroup071
open FranklMaxCert FranklRecovery.ArcBox FranklRecovery.Scalar
set_option maxHeartbeats 4000000
namespace FranklRecovery.ArcData
theorem RecoveredArcPiece22 :piece 2 2 :=by
  change Region (⟨1/2,57/100⟩:QBox) (⟨1/2,57/100⟩:QBox) .calibrated .calibrated
  exact RecoveredArcBatch295
#print axioms RecoveredArcPiece22
end FranklRecovery.ArcData
