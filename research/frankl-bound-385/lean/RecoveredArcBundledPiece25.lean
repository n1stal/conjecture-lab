import RecoveredArcExactJoin
import RecoveredArcGroup072
open FranklMaxCert FranklRecovery.ArcBox FranklRecovery.Scalar
set_option maxHeartbeats 4000000
namespace FranklRecovery.ArcData
theorem RecoveredArcPiece25 :piece 2 5 :=by
  change Region (⟨1/2,57/100⟩:QBox) (⟨7/8,1⟩:QBox) .calibrated .base
  exact RecoveredArcBatch301
#print axioms RecoveredArcPiece25
end FranklRecovery.ArcData
