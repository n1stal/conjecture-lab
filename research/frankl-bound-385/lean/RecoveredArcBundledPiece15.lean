import RecoveredArcExactJoin
import RecoveredArcGroup071
open FranklMaxCert FranklRecovery.ArcBox FranklRecovery.Scalar
set_option maxHeartbeats 4000000
namespace FranklRecovery.ArcData
theorem RecoveredArcPiece15 :piece 1 5 :=by
  change Region (⟨2/5,1/2⟩:QBox) (⟨7/8,1⟩:QBox) .linear .base
  exact RecoveredArcBatch294
#print axioms RecoveredArcPiece15
end FranklRecovery.ArcData
