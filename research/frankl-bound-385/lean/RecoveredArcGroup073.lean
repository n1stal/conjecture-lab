import RecoveredArcTree
open FranklMaxCert FranklRecovery.ArcBox FranklRecovery.Scalar
set_option maxRecDepth 100000
set_option maxHeartbeats 70000000
namespace FranklRecovery.ArcData
theorem RecoveredArcBatch303 :Region (⟨253/400,139/200⟩:QBox) (⟨57/100,139/200⟩:QBox) .arc .arc :=by
  exact tree_sound (t:=(Tree.r (Tree.l Tree.tip (Tree.r Tree.tip Tree.tip)) Tree.tip)) (n:=0) (i:=.arc) (j:=.arc) (X:=(⟨253/400,139/200⟩:QBox)) (Y:=(⟨57/100,139/200⟩:QBox)) (by decide +kernel : checkTree 0 .arc .arc (Tree.r (Tree.l Tree.tip (Tree.r Tree.tip Tree.tip)) Tree.tip) (⟨253/400,139/200⟩:QBox) (⟨57/100,139/200⟩:QBox)=true)
#print axioms RecoveredArcBatch303


theorem RecoveredArcBatch304 :Region (⟨57/100,253/400⟩:QBox) (⟨139/200,157/200⟩:QBox) .arc .base :=by
  exact tree_sound (t:=(Tree.r (Tree.l (Tree.r Tree.tip Tree.tip) Tree.tip) Tree.tip)) (n:=0) (i:=.arc) (j:=.base) (X:=(⟨57/100,253/400⟩:QBox)) (Y:=(⟨139/200,157/200⟩:QBox)) (by decide +kernel : checkTree 0 .arc .base (Tree.r (Tree.l (Tree.r Tree.tip Tree.tip) Tree.tip) Tree.tip) (⟨57/100,253/400⟩:QBox) (⟨139/200,157/200⟩:QBox)=true)
#print axioms RecoveredArcBatch304


theorem RecoveredArcBatch305 :Region (⟨253/400,139/200⟩:QBox) (⟨139/200,157/200⟩:QBox) .arc .base :=by
  exact tree_sound (t:=(Tree.r Tree.tip (Tree.l Tree.tip (Tree.r Tree.tip Tree.tip)))) (n:=0) (i:=.arc) (j:=.base) (X:=(⟨253/400,139/200⟩:QBox)) (Y:=(⟨139/200,157/200⟩:QBox)) (by decide +kernel : checkTree 0 .arc .base (Tree.r Tree.tip (Tree.l Tree.tip (Tree.r Tree.tip Tree.tip))) (⟨253/400,139/200⟩:QBox) (⟨139/200,157/200⟩:QBox)=true)
#print axioms RecoveredArcBatch305


theorem RecoveredArcBatch306 :Region (⟨57/100,139/200⟩:QBox) (⟨157/200,7/8⟩:QBox) .arc .base :=by
  exact tree_sound (t:=(Tree.l (Tree.r Tree.tip Tree.tip) (Tree.r Tree.tip Tree.tip))) (n:=0) (i:=.arc) (j:=.base) (X:=(⟨57/100,139/200⟩:QBox)) (Y:=(⟨157/200,7/8⟩:QBox)) (by decide +kernel : checkTree 0 .arc .base (Tree.l (Tree.r Tree.tip Tree.tip) (Tree.r Tree.tip Tree.tip)) (⟨57/100,139/200⟩:QBox) (⟨157/200,7/8⟩:QBox)=true)
#print axioms RecoveredArcBatch306


end FranklRecovery.ArcData
