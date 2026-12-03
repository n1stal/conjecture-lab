import RecoveredArcExactJoin
import RecoveredArcGroup069
import RecoveredArcGroup070
open FranklMaxCert FranklRecovery.ArcBox FranklRecovery.Scalar
set_option maxHeartbeats 4000000
namespace FranklRecovery.ArcData
private theorem join13node0 :Region (⟨2/5,1/2⟩:QBox) (⟨253/400,139/200⟩:QBox) .linear .arc :=
  exact_join_x (⟨2/5,1/2⟩:QBox) (⟨253/400,139/200⟩:QBox) (⟨2/5,9/20⟩:QBox) (⟨9/20,1/2⟩:QBox) .linear .arc (by decide +kernel) (by decide +kernel) RecoveredArcBatch289 RecoveredArcBatch290

private theorem join13node1 :Region (⟨2/5,1/2⟩:QBox) (⟨57/100,139/200⟩:QBox) .linear .arc :=
  exact_join_y (⟨2/5,1/2⟩:QBox) (⟨57/100,139/200⟩:QBox) (⟨57/100,253/400⟩:QBox) (⟨253/400,139/200⟩:QBox) .linear .arc (by decide +kernel) (by decide +kernel) RecoveredArcBatch288 join13node0

theorem RecoveredArcPiece13 :piece 1 3 :=by
  change Region (⟨2/5,1/2⟩:QBox) (⟨57/100,139/200⟩:QBox) .linear .arc
  exact join13node1
#print axioms RecoveredArcPiece13
end FranklRecovery.ArcData
