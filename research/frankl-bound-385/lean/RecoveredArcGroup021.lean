import RecoveredArcTree
open FranklMaxCert FranklRecovery.ArcBox FranklRecovery.Scalar
set_option maxRecDepth 100000
set_option maxHeartbeats 70000000
namespace FranklRecovery.ArcData
theorem RecoveredArcBatch079 :Region (⟨7/20,3/8⟩:QBox) (⟨17/40,9/20⟩:QBox) .base .linear :=by
  exact tree_sound (t:=(Tree.l (Tree.r Tree.tip Tree.tip) (Tree.r Tree.tip Tree.tip))) (n:=0) (i:=.base) (j:=.linear) (X:=(⟨7/20,3/8⟩:QBox)) (Y:=(⟨17/40,9/20⟩:QBox)) (by decide +kernel : checkTree 0 .base .linear (Tree.l (Tree.r Tree.tip Tree.tip) (Tree.r Tree.tip Tree.tip)) (⟨7/20,3/8⟩:QBox) (⟨17/40,9/20⟩:QBox)=true)
#print axioms RecoveredArcBatch079


theorem RecoveredArcBatch080 :Region (⟨3/8,2/5⟩:QBox) (⟨2/5,17/40⟩:QBox) .base .linear :=by
  exact tree_sound (t:=(Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) Tree.tip) (Tree.r (Tree.l Tree.tip Tree.tip) Tree.tip))) (n:=0) (i:=.base) (j:=.linear) (X:=(⟨3/8,2/5⟩:QBox)) (Y:=(⟨2/5,17/40⟩:QBox)) (by decide +kernel : checkTree 0 .base .linear (Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) Tree.tip) (Tree.r (Tree.l Tree.tip Tree.tip) Tree.tip)) (⟨3/8,2/5⟩:QBox) (⟨2/5,17/40⟩:QBox)=true)
#print axioms RecoveredArcBatch080


theorem RecoveredArcBatch081 :Region (⟨3/8,2/5⟩:QBox) (⟨17/40,9/20⟩:QBox) .base .linear :=by
  exact tree_sound (t:=(Tree.l (Tree.r Tree.tip Tree.tip) (Tree.r Tree.tip Tree.tip))) (n:=0) (i:=.base) (j:=.linear) (X:=(⟨3/8,2/5⟩:QBox)) (Y:=(⟨17/40,9/20⟩:QBox)) (by decide +kernel : checkTree 0 .base .linear (Tree.l (Tree.r Tree.tip Tree.tip) (Tree.r Tree.tip Tree.tip)) (⟨3/8,2/5⟩:QBox) (⟨17/40,9/20⟩:QBox)=true)
#print axioms RecoveredArcBatch081


end FranklRecovery.ArcData
