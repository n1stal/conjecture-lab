import RecoveredArcExactJoin
import RecoveredArcGroup069
open FranklMaxCert FranklRecovery.ArcBox FranklRecovery.Scalar
set_option maxHeartbeats 4000000
namespace FranklRecovery.ArcData
theorem RecoveredArcPiece12 :piece 1 2 :=by
  change Region (⟨2/5,1/2⟩:QBox) (⟨1/2,57/100⟩:QBox) .linear .calibrated
  exact RecoveredArcBatch287
#print axioms RecoveredArcPiece12
end FranklRecovery.ArcData
