import RecoveredArcTree
open FranklMaxCert FranklRecovery.ArcBox FranklRecovery.Scalar
set_option maxRecDepth 100000
set_option maxHeartbeats 70000000
namespace FranklRecovery.ArcData
theorem RecoveredArcBatch099 :Region (⟨0,1/320⟩:QBox) (⟨1663/3200,167/320⟩:QBox) .base .calibrated :=by
  exact tree_sound (t:=(Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip)) (n:=0) (i:=.base) (j:=.calibrated) (X:=(⟨0,1/320⟩:QBox)) (Y:=(⟨1663/3200,167/320⟩:QBox)) (by decide +kernel : checkTree 0 .base .calibrated (Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip) (⟨0,1/320⟩:QBox) (⟨1663/3200,167/320⟩:QBox)=true)
#print axioms RecoveredArcBatch099


theorem RecoveredArcBatch100 :Region (⟨1/320,1/160⟩:QBox) (⟨207/400,167/320⟩:QBox) .base .calibrated :=by
  exact tree_sound (t:=Tree.tip) (n:=0) (i:=.base) (j:=.calibrated) (X:=(⟨1/320,1/160⟩:QBox)) (Y:=(⟨207/400,167/320⟩:QBox)) (by decide +kernel : checkTree 0 .base .calibrated Tree.tip (⟨1/320,1/160⟩:QBox) (⟨207/400,167/320⟩:QBox)=true)
#print axioms RecoveredArcBatch100


theorem RecoveredArcBatch101 :Region (⟨0,1/320⟩:QBox) (⟨167/320,1677/3200⟩:QBox) .base .calibrated :=by
  exact tree_sound (t:=(Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip)) (n:=0) (i:=.base) (j:=.calibrated) (X:=(⟨0,1/320⟩:QBox)) (Y:=(⟨167/320,1677/3200⟩:QBox)) (by decide +kernel : checkTree 0 .base .calibrated (Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip) (⟨0,1/320⟩:QBox) (⟨167/320,1677/3200⟩:QBox)=true)
#print axioms RecoveredArcBatch101


theorem RecoveredArcBatch102 :Region (⟨0,1/320⟩:QBox) (⟨1677/3200,421/800⟩:QBox) .base .calibrated :=by
  exact tree_sound (t:=(Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip)) (n:=0) (i:=.base) (j:=.calibrated) (X:=(⟨0,1/320⟩:QBox)) (Y:=(⟨1677/3200,421/800⟩:QBox)) (by decide +kernel : checkTree 0 .base .calibrated (Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip) (⟨0,1/320⟩:QBox) (⟨1677/3200,421/800⟩:QBox)=true)
#print axioms RecoveredArcBatch102


end FranklRecovery.ArcData
