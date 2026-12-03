import RecoveredArcTree
open FranklMaxCert FranklRecovery.ArcBox FranklRecovery.Scalar
set_option maxRecDepth 100000
set_option maxHeartbeats 70000000
namespace FranklRecovery.ArcData
theorem RecoveredArcBatch103 :Region (⟨1/320,1/160⟩:QBox) (⟨167/320,421/800⟩:QBox) .base .calibrated :=by
  exact tree_sound (t:=Tree.tip) (n:=0) (i:=.base) (j:=.calibrated) (X:=(⟨1/320,1/160⟩:QBox)) (Y:=(⟨167/320,421/800⟩:QBox)) (by decide +kernel : checkTree 0 .base .calibrated Tree.tip (⟨1/320,1/160⟩:QBox) (⟨167/320,421/800⟩:QBox)=true)
#print axioms RecoveredArcBatch103


theorem RecoveredArcBatch104 :Region (⟨1/160,1/80⟩:QBox) (⟨207/400,421/800⟩:QBox) .base .calibrated :=by
  exact tree_sound (t:=Tree.tip) (n:=0) (i:=.base) (j:=.calibrated) (X:=(⟨1/160,1/80⟩:QBox)) (Y:=(⟨207/400,421/800⟩:QBox)) (by decide +kernel : checkTree 0 .base .calibrated Tree.tip (⟨1/160,1/80⟩:QBox) (⟨207/400,421/800⟩:QBox)=true)
#print axioms RecoveredArcBatch104


theorem RecoveredArcBatch105 :Region (⟨0,1/320⟩:QBox) (⟨421/800,1691/3200⟩:QBox) .base .calibrated :=by
  exact tree_sound (t:=(Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip)) (n:=0) (i:=.base) (j:=.calibrated) (X:=(⟨0,1/320⟩:QBox)) (Y:=(⟨421/800,1691/3200⟩:QBox)) (by decide +kernel : checkTree 0 .base .calibrated (Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip) (⟨0,1/320⟩:QBox) (⟨421/800,1691/3200⟩:QBox)=true)
#print axioms RecoveredArcBatch105


theorem RecoveredArcBatch106 :Region (⟨0,1/320⟩:QBox) (⟨1691/3200,849/1600⟩:QBox) .base .calibrated :=by
  exact tree_sound (t:=(Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip)) (n:=0) (i:=.base) (j:=.calibrated) (X:=(⟨0,1/320⟩:QBox)) (Y:=(⟨1691/3200,849/1600⟩:QBox)) (by decide +kernel : checkTree 0 .base .calibrated (Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip) (⟨0,1/320⟩:QBox) (⟨1691/3200,849/1600⟩:QBox)=true)
#print axioms RecoveredArcBatch106


theorem RecoveredArcBatch107 :Region (⟨1/320,1/160⟩:QBox) (⟨421/800,849/1600⟩:QBox) .base .calibrated :=by
  exact tree_sound (t:=Tree.tip) (n:=0) (i:=.base) (j:=.calibrated) (X:=(⟨1/320,1/160⟩:QBox)) (Y:=(⟨421/800,849/1600⟩:QBox)) (by decide +kernel : checkTree 0 .base .calibrated Tree.tip (⟨1/320,1/160⟩:QBox) (⟨421/800,849/1600⟩:QBox)=true)
#print axioms RecoveredArcBatch107


end FranklRecovery.ArcData
