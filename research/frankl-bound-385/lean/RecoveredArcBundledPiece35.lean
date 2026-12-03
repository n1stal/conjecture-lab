import RecoveredArcExactJoin
import RecoveredArcGroup074
open FranklMaxCert FranklRecovery.ArcBox FranklRecovery.Scalar
set_option maxHeartbeats 4000000
namespace FranklRecovery.ArcData
theorem RecoveredArcPiece35 :piece 3 5 :=by
  change Region (⟨57/100,139/200⟩:QBox) (⟨7/8,1⟩:QBox) .arc .base
  exact RecoveredArcBatch307
#print axioms RecoveredArcPiece35
end FranklRecovery.ArcData
