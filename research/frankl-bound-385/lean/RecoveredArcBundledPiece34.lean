import RecoveredArcExactJoin
import RecoveredArcGroup073
open FranklMaxCert FranklRecovery.ArcBox FranklRecovery.Scalar
set_option maxHeartbeats 4000000
namespace FranklRecovery.ArcData
private theorem join34node0 :Region (⟨57/100,139/200⟩:QBox) (⟨139/200,157/200⟩:QBox) .arc .base :=
  exact_join_x (⟨57/100,139/200⟩:QBox) (⟨139/200,157/200⟩:QBox) (⟨57/100,253/400⟩:QBox) (⟨253/400,139/200⟩:QBox) .arc .base (by decide +kernel) (by decide +kernel) RecoveredArcBatch304 RecoveredArcBatch305

private theorem join34node1 :Region (⟨57/100,139/200⟩:QBox) (⟨139/200,7/8⟩:QBox) .arc .base :=
  exact_join_y (⟨57/100,139/200⟩:QBox) (⟨139/200,7/8⟩:QBox) (⟨139/200,157/200⟩:QBox) (⟨157/200,7/8⟩:QBox) .arc .base (by decide +kernel) (by decide +kernel) join34node0 RecoveredArcBatch306

theorem RecoveredArcPiece34 :piece 3 4 :=by
  change Region (⟨57/100,139/200⟩:QBox) (⟨139/200,7/8⟩:QBox) .arc .base
  exact join34node1
#print axioms RecoveredArcPiece34
end FranklRecovery.ArcData
