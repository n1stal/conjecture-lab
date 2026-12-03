import RecoveredArcTree
open FranklMaxCert FranklRecovery.ArcBox FranklRecovery.Scalar
set_option maxRecDepth 100000
set_option maxHeartbeats 70000000
namespace FranklRecovery.ArcData
theorem RecoveredArcBatch283 :Region (⟨3/10,2/5⟩:QBox) (⟨57/100,253/400⟩:QBox) .base .arc :=by
  exact tree_sound (t:=(Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) Tree.tip) (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)))) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨3/10,2/5⟩:QBox)) (Y:=(⟨57/100,253/400⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc (Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) Tree.tip) (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip))) (⟨3/10,2/5⟩:QBox) (⟨57/100,253/400⟩:QBox)=true)
#print axioms RecoveredArcBatch283


theorem RecoveredArcBatch284 :Region (⟨3/10,2/5⟩:QBox) (⟨253/400,139/200⟩:QBox) .base .arc :=by
  exact tree_sound (t:=(Tree.l (Tree.r Tree.tip Tree.tip) (Tree.r Tree.tip Tree.tip))) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨3/10,2/5⟩:QBox)) (Y:=(⟨253/400,139/200⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc (Tree.l (Tree.r Tree.tip Tree.tip) (Tree.r Tree.tip Tree.tip)) (⟨3/10,2/5⟩:QBox) (⟨253/400,139/200⟩:QBox)=true)
#print axioms RecoveredArcBatch284


theorem RecoveredArcBatch285 :Region (⟨2/5,9/20⟩:QBox) (⟨2/5,1/2⟩:QBox) .linear .linear :=by
  exact tree_sound (t:=(Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip))) (n:=0) (i:=.linear) (j:=.linear) (X:=(⟨2/5,9/20⟩:QBox)) (Y:=(⟨2/5,1/2⟩:QBox)) (by decide +kernel : checkTree 0 .linear .linear (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) (⟨2/5,9/20⟩:QBox) (⟨2/5,1/2⟩:QBox)=true)
#print axioms RecoveredArcBatch285


end FranklRecovery.ArcData
