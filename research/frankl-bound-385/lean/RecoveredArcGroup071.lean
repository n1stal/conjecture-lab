import RecoveredArcTree
open FranklMaxCert FranklRecovery.ArcBox FranklRecovery.Scalar
set_option maxRecDepth 100000
set_option maxHeartbeats 70000000
namespace FranklRecovery.ArcData
theorem RecoveredArcBatch293 :Region (⟨2/5,1/2⟩:QBox) (⟨157/200,7/8⟩:QBox) .linear .base :=by
  exact tree_sound (t:=(Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) Tree.tip) Tree.tip)) (n:=0) (i:=.linear) (j:=.base) (X:=(⟨2/5,1/2⟩:QBox)) (Y:=(⟨157/200,7/8⟩:QBox)) (by decide +kernel : checkTree 0 .linear .base (Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) Tree.tip) Tree.tip) (⟨2/5,1/2⟩:QBox) (⟨157/200,7/8⟩:QBox)=true)
#print axioms RecoveredArcBatch293


theorem RecoveredArcBatch294 :Region (⟨2/5,1/2⟩:QBox) (⟨7/8,1⟩:QBox) .linear .base :=by
  exact tree_sound (t:=Tree.tip) (n:=0) (i:=.linear) (j:=.base) (X:=(⟨2/5,1/2⟩:QBox)) (Y:=(⟨7/8,1⟩:QBox)) (by decide +kernel : checkTree 0 .linear .base Tree.tip (⟨2/5,1/2⟩:QBox) (⟨7/8,1⟩:QBox)=true)
#print axioms RecoveredArcBatch294


theorem RecoveredArcBatch295 :Region (⟨1/2,57/100⟩:QBox) (⟨1/2,57/100⟩:QBox) .calibrated .calibrated :=by
  exact tree_sound (t:=(Tree.l Tree.tip (Tree.r Tree.tip Tree.tip))) (n:=0) (i:=.calibrated) (j:=.calibrated) (X:=(⟨1/2,57/100⟩:QBox)) (Y:=(⟨1/2,57/100⟩:QBox)) (by decide +kernel : checkTree 0 .calibrated .calibrated (Tree.l Tree.tip (Tree.r Tree.tip Tree.tip)) (⟨1/2,57/100⟩:QBox) (⟨1/2,57/100⟩:QBox)=true)
#print axioms RecoveredArcBatch295


theorem RecoveredArcBatch296 :Region (⟨1/2,57/100⟩:QBox) (⟨57/100,253/400⟩:QBox) .calibrated .arc :=by
  exact tree_sound (t:=(Tree.l Tree.tip Tree.tip)) (n:=0) (i:=.calibrated) (j:=.arc) (X:=(⟨1/2,57/100⟩:QBox)) (Y:=(⟨57/100,253/400⟩:QBox)) (by decide +kernel : checkTree 0 .calibrated .arc (Tree.l Tree.tip Tree.tip) (⟨1/2,57/100⟩:QBox) (⟨57/100,253/400⟩:QBox)=true)
#print axioms RecoveredArcBatch296


theorem RecoveredArcBatch297 :Region (⟨1/2,57/100⟩:QBox) (⟨253/400,139/200⟩:QBox) .calibrated .arc :=by
  exact tree_sound (t:=(Tree.l (Tree.r Tree.tip (Tree.l Tree.tip Tree.tip)) (Tree.r Tree.tip (Tree.l Tree.tip Tree.tip)))) (n:=0) (i:=.calibrated) (j:=.arc) (X:=(⟨1/2,57/100⟩:QBox)) (Y:=(⟨253/400,139/200⟩:QBox)) (by decide +kernel : checkTree 0 .calibrated .arc (Tree.l (Tree.r Tree.tip (Tree.l Tree.tip Tree.tip)) (Tree.r Tree.tip (Tree.l Tree.tip Tree.tip))) (⟨1/2,57/100⟩:QBox) (⟨253/400,139/200⟩:QBox)=true)
#print axioms RecoveredArcBatch297


end FranklRecovery.ArcData
