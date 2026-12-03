import RecoveredArcExactJoin
import RecoveredArcGroup068
import RecoveredArcGroup069
open FranklMaxCert FranklRecovery.ArcBox FranklRecovery.Scalar
set_option maxHeartbeats 4000000
namespace FranklRecovery.ArcData
private theorem join11node0 :Region (⟨2/5,1/2⟩:QBox) (⟨2/5,1/2⟩:QBox) .linear .linear :=
  exact_join_x (⟨2/5,1/2⟩:QBox) (⟨2/5,1/2⟩:QBox) (⟨2/5,9/20⟩:QBox) (⟨9/20,1/2⟩:QBox) .linear .linear (by decide +kernel) (by decide +kernel) RecoveredArcBatch285 RecoveredArcBatch286

theorem RecoveredArcPiece11 :piece 1 1 :=by
  change Region (⟨2/5,1/2⟩:QBox) (⟨2/5,1/2⟩:QBox) .linear .linear
  exact join11node0
#print axioms RecoveredArcPiece11
end FranklRecovery.ArcData
