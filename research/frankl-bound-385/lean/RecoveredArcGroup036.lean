import RecoveredArcTree
open FranklMaxCert FranklRecovery.ArcBox FranklRecovery.Scalar
set_option maxRecDepth 100000
set_option maxHeartbeats 70000000
namespace FranklRecovery.ArcData
theorem RecoveredArcBatch144 :Region (⟨1/40,1/20⟩:QBox) (⟨107/200,57/100⟩:QBox) .base .calibrated :=by
  exact tree_sound (t:=(Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip))) (n:=0) (i:=.base) (j:=.calibrated) (X:=(⟨1/40,1/20⟩:QBox)) (Y:=(⟨107/200,57/100⟩:QBox)) (by decide +kernel : checkTree 0 .base .calibrated (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) (⟨1/40,1/20⟩:QBox) (⟨107/200,57/100⟩:QBox)=true)
#print axioms RecoveredArcBatch144


theorem RecoveredArcBatch145 :Region (⟨1/20,1/10⟩:QBox) (⟨1/2,107/200⟩:QBox) .base .calibrated :=by
  exact tree_sound (t:=(Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip)) (n:=0) (i:=.base) (j:=.calibrated) (X:=(⟨1/20,1/10⟩:QBox)) (Y:=(⟨1/2,107/200⟩:QBox)) (by decide +kernel : checkTree 0 .base .calibrated (Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip) (⟨1/20,1/10⟩:QBox) (⟨1/2,107/200⟩:QBox)=true)
#print axioms RecoveredArcBatch145


theorem RecoveredArcBatch146 :Region (⟨1/20,1/10⟩:QBox) (⟨107/200,57/100⟩:QBox) .base .calibrated :=by
  exact tree_sound (t:=(Tree.l (Tree.r Tree.tip Tree.tip) Tree.tip)) (n:=0) (i:=.base) (j:=.calibrated) (X:=(⟨1/20,1/10⟩:QBox)) (Y:=(⟨107/200,57/100⟩:QBox)) (by decide +kernel : checkTree 0 .base .calibrated (Tree.l (Tree.r Tree.tip Tree.tip) Tree.tip) (⟨1/20,1/10⟩:QBox) (⟨107/200,57/100⟩:QBox)=true)
#print axioms RecoveredArcBatch146


theorem RecoveredArcBatch147 :Region (⟨1/10,3/20⟩:QBox) (⟨1/2,57/100⟩:QBox) .base .calibrated :=by
  exact tree_sound (t:=(Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip))) (n:=0) (i:=.base) (j:=.calibrated) (X:=(⟨1/10,3/20⟩:QBox)) (Y:=(⟨1/2,57/100⟩:QBox)) (by decide +kernel : checkTree 0 .base .calibrated (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) (⟨1/10,3/20⟩:QBox) (⟨1/2,57/100⟩:QBox)=true)
#print axioms RecoveredArcBatch147


end FranklRecovery.ArcData
