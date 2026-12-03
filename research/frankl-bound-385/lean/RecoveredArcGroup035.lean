import RecoveredArcTree
open FranklMaxCert FranklRecovery.ArcBox FranklRecovery.Scalar
set_option maxRecDepth 100000
set_option maxHeartbeats 70000000
namespace FranklRecovery.ArcData
theorem RecoveredArcBatch139 :Region (⟨0,1/320⟩:QBox) (⟨181/320,1817/3200⟩:QBox) .base .calibrated :=by
  exact tree_sound (t:=(Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip)) (n:=0) (i:=.base) (j:=.calibrated) (X:=(⟨0,1/320⟩:QBox)) (Y:=(⟨181/320,1817/3200⟩:QBox)) (by decide +kernel : checkTree 0 .base .calibrated (Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip) (⟨0,1/320⟩:QBox) (⟨181/320,1817/3200⟩:QBox)=true)
#print axioms RecoveredArcBatch139


theorem RecoveredArcBatch140 :Region (⟨0,1/320⟩:QBox) (⟨1817/3200,57/100⟩:QBox) .base .calibrated :=by
  exact tree_sound (t:=(Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip)) (n:=0) (i:=.base) (j:=.calibrated) (X:=(⟨0,1/320⟩:QBox)) (Y:=(⟨1817/3200,57/100⟩:QBox)) (by decide +kernel : checkTree 0 .base .calibrated (Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip) (⟨0,1/320⟩:QBox) (⟨1817/3200,57/100⟩:QBox)=true)
#print axioms RecoveredArcBatch140


theorem RecoveredArcBatch141 :Region (⟨1/320,1/160⟩:QBox) (⟨181/320,57/100⟩:QBox) .base .calibrated :=by
  exact tree_sound (t:=Tree.tip) (n:=0) (i:=.base) (j:=.calibrated) (X:=(⟨1/320,1/160⟩:QBox)) (Y:=(⟨181/320,57/100⟩:QBox)) (by decide +kernel : checkTree 0 .base .calibrated Tree.tip (⟨1/320,1/160⟩:QBox) (⟨181/320,57/100⟩:QBox)=true)
#print axioms RecoveredArcBatch141


theorem RecoveredArcBatch142 :Region (⟨1/160,1/80⟩:QBox) (⟨449/800,57/100⟩:QBox) .base .calibrated :=by
  exact tree_sound (t:=Tree.tip) (n:=0) (i:=.base) (j:=.calibrated) (X:=(⟨1/160,1/80⟩:QBox)) (Y:=(⟨449/800,57/100⟩:QBox)) (by decide +kernel : checkTree 0 .base .calibrated Tree.tip (⟨1/160,1/80⟩:QBox) (⟨449/800,57/100⟩:QBox)=true)
#print axioms RecoveredArcBatch142


theorem RecoveredArcBatch143 :Region (⟨1/80,1/40⟩:QBox) (⟨221/400,57/100⟩:QBox) .base .calibrated :=by
  exact tree_sound (t:=(Tree.r (Tree.l Tree.tip Tree.tip) Tree.tip)) (n:=0) (i:=.base) (j:=.calibrated) (X:=(⟨1/80,1/40⟩:QBox)) (Y:=(⟨221/400,57/100⟩:QBox)) (by decide +kernel : checkTree 0 .base .calibrated (Tree.r (Tree.l Tree.tip Tree.tip) Tree.tip) (⟨1/80,1/40⟩:QBox) (⟨221/400,57/100⟩:QBox)=true)
#print axioms RecoveredArcBatch143


end FranklRecovery.ArcData
