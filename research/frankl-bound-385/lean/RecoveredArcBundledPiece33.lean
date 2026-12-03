import RecoveredArcExactJoin
import RecoveredArcGroup072
import RecoveredArcGroup073
open FranklMaxCert FranklRecovery.ArcBox FranklRecovery.Scalar
set_option maxHeartbeats 4000000
namespace FranklRecovery.ArcData
private theorem join33node0 :Region (⟨57/100,139/200⟩:QBox) (⟨57/100,139/200⟩:QBox) .arc .arc :=
  exact_join_x (⟨57/100,139/200⟩:QBox) (⟨57/100,139/200⟩:QBox) (⟨57/100,253/400⟩:QBox) (⟨253/400,139/200⟩:QBox) .arc .arc (by decide +kernel) (by decide +kernel) RecoveredArcBatch302 RecoveredArcBatch303

theorem RecoveredArcPiece33 :piece 3 3 :=by
  change Region (⟨57/100,139/200⟩:QBox) (⟨57/100,139/200⟩:QBox) .arc .arc
  exact join33node0
#print axioms RecoveredArcPiece33
end FranklRecovery.ArcData
