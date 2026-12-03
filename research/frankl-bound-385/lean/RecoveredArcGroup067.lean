import RecoveredArcTree
open FranklMaxCert FranklRecovery.ArcBox FranklRecovery.Scalar
set_option maxRecDepth 100000
set_option maxHeartbeats 70000000
namespace FranklRecovery.ArcData
theorem RecoveredArcBatch280 :Region (⟨1/10,1/5⟩:QBox) (⟨253/400,139/200⟩:QBox) .base .arc :=by
  exact tree_sound (t:=(Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) (Tree.r Tree.tip Tree.tip))) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨1/10,1/5⟩:QBox)) (Y:=(⟨253/400,139/200⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc (Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) (Tree.r Tree.tip Tree.tip)) (⟨1/10,1/5⟩:QBox) (⟨253/400,139/200⟩:QBox)=true)
#print axioms RecoveredArcBatch280


theorem RecoveredArcBatch281 :Region (⟨1/5,3/10⟩:QBox) (⟨57/100,253/400⟩:QBox) .base .arc :=by
  exact tree_sound (t:=(Tree.l (Tree.r Tree.tip Tree.tip) (Tree.r (Tree.l Tree.tip Tree.tip) Tree.tip))) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨1/5,3/10⟩:QBox)) (Y:=(⟨57/100,253/400⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc (Tree.l (Tree.r Tree.tip Tree.tip) (Tree.r (Tree.l Tree.tip Tree.tip) Tree.tip)) (⟨1/5,3/10⟩:QBox) (⟨57/100,253/400⟩:QBox)=true)
#print axioms RecoveredArcBatch281


theorem RecoveredArcBatch282 :Region (⟨1/5,3/10⟩:QBox) (⟨253/400,139/200⟩:QBox) .base .arc :=by
  exact tree_sound (t:=(Tree.l (Tree.r Tree.tip Tree.tip) (Tree.r Tree.tip Tree.tip))) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨1/5,3/10⟩:QBox)) (Y:=(⟨253/400,139/200⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc (Tree.l (Tree.r Tree.tip Tree.tip) (Tree.r Tree.tip Tree.tip)) (⟨1/5,3/10⟩:QBox) (⟨253/400,139/200⟩:QBox)=true)
#print axioms RecoveredArcBatch282


end FranklRecovery.ArcData
