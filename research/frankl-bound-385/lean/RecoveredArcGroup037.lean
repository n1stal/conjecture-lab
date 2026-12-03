import RecoveredArcTree
open FranklMaxCert FranklRecovery.ArcBox FranklRecovery.Scalar
set_option maxRecDepth 100000
set_option maxHeartbeats 70000000
namespace FranklRecovery.ArcData
theorem RecoveredArcBatch148 :Region (⟨3/20,1/5⟩:QBox) (⟨1/2,57/100⟩:QBox) .base .calibrated :=by
  exact tree_sound (t:=(Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip))) (n:=0) (i:=.base) (j:=.calibrated) (X:=(⟨3/20,1/5⟩:QBox)) (Y:=(⟨1/2,57/100⟩:QBox)) (by decide +kernel : checkTree 0 .base .calibrated (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) (⟨3/20,1/5⟩:QBox) (⟨1/2,57/100⟩:QBox)=true)
#print axioms RecoveredArcBatch148


theorem RecoveredArcBatch149 :Region (⟨1/5,1/4⟩:QBox) (⟨1/2,57/100⟩:QBox) .base .calibrated :=by
  exact tree_sound (t:=(Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip))) (n:=0) (i:=.base) (j:=.calibrated) (X:=(⟨1/5,1/4⟩:QBox)) (Y:=(⟨1/2,57/100⟩:QBox)) (by decide +kernel : checkTree 0 .base .calibrated (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) (⟨1/5,1/4⟩:QBox) (⟨1/2,57/100⟩:QBox)=true)
#print axioms RecoveredArcBatch149


theorem RecoveredArcBatch150 :Region (⟨1/4,3/10⟩:QBox) (⟨1/2,57/100⟩:QBox) .base .calibrated :=by
  exact tree_sound (t:=(Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip))) (n:=0) (i:=.base) (j:=.calibrated) (X:=(⟨1/4,3/10⟩:QBox)) (Y:=(⟨1/2,57/100⟩:QBox)) (by decide +kernel : checkTree 0 .base .calibrated (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) (⟨1/4,3/10⟩:QBox) (⟨1/2,57/100⟩:QBox)=true)
#print axioms RecoveredArcBatch150


theorem RecoveredArcBatch151 :Region (⟨3/10,7/20⟩:QBox) (⟨1/2,57/100⟩:QBox) .base .calibrated :=by
  exact tree_sound (t:=(Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip))) (n:=0) (i:=.base) (j:=.calibrated) (X:=(⟨3/10,7/20⟩:QBox)) (Y:=(⟨1/2,57/100⟩:QBox)) (by decide +kernel : checkTree 0 .base .calibrated (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) (⟨3/10,7/20⟩:QBox) (⟨1/2,57/100⟩:QBox)=true)
#print axioms RecoveredArcBatch151


end FranklRecovery.ArcData
