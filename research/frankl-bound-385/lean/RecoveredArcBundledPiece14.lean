import RecoveredArcExactJoin
import RecoveredArcGroup070
import RecoveredArcGroup071
open FranklMaxCert FranklRecovery.ArcBox FranklRecovery.Scalar
set_option maxHeartbeats 4000000
namespace FranklRecovery.ArcData
private theorem join14node0 :Region (⟨2/5,1/2⟩:QBox) (⟨139/200,157/200⟩:QBox) .linear .base :=
  exact_join_x (⟨2/5,1/2⟩:QBox) (⟨139/200,157/200⟩:QBox) (⟨2/5,9/20⟩:QBox) (⟨9/20,1/2⟩:QBox) .linear .base (by decide +kernel) (by decide +kernel) RecoveredArcBatch291 RecoveredArcBatch292

private theorem join14node1 :Region (⟨2/5,1/2⟩:QBox) (⟨139/200,7/8⟩:QBox) .linear .base :=
  exact_join_y (⟨2/5,1/2⟩:QBox) (⟨139/200,7/8⟩:QBox) (⟨139/200,157/200⟩:QBox) (⟨157/200,7/8⟩:QBox) .linear .base (by decide +kernel) (by decide +kernel) join14node0 RecoveredArcBatch293

theorem RecoveredArcPiece14 :piece 1 4 :=by
  change Region (⟨2/5,1/2⟩:QBox) (⟨139/200,7/8⟩:QBox) .linear .base
  exact join14node1
#print axioms RecoveredArcPiece14
end FranklRecovery.ArcData
