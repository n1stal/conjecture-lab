import RecoveredArcTree
open FranklMaxCert FranklRecovery.ArcBox FranklRecovery.Scalar
set_option maxRecDepth 100000
set_option maxHeartbeats 70000000
namespace FranklRecovery.ArcData
theorem RecoveredArcBatch067 :Region (⟨1/10,3/20⟩:QBox) (⟨9/20,1/2⟩:QBox) .base .linear :=by
  exact tree_sound (t:=(Tree.l (Tree.r Tree.tip Tree.tip) Tree.tip)) (n:=0) (i:=.base) (j:=.linear) (X:=(⟨1/10,3/20⟩:QBox)) (Y:=(⟨9/20,1/2⟩:QBox)) (by decide +kernel : checkTree 0 .base .linear (Tree.l (Tree.r Tree.tip Tree.tip) Tree.tip) (⟨1/10,3/20⟩:QBox) (⟨9/20,1/2⟩:QBox)=true)
#print axioms RecoveredArcBatch067


theorem RecoveredArcBatch068 :Region (⟨3/20,1/5⟩:QBox) (⟨2/5,9/20⟩:QBox) .base .linear :=by
  exact tree_sound (t:=(Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) Tree.tip) (Tree.r (Tree.l Tree.tip Tree.tip) Tree.tip))) (n:=0) (i:=.base) (j:=.linear) (X:=(⟨3/20,1/5⟩:QBox)) (Y:=(⟨2/5,9/20⟩:QBox)) (by decide +kernel : checkTree 0 .base .linear (Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) Tree.tip) (Tree.r (Tree.l Tree.tip Tree.tip) Tree.tip)) (⟨3/20,1/5⟩:QBox) (⟨2/5,9/20⟩:QBox)=true)
#print axioms RecoveredArcBatch068


theorem RecoveredArcBatch069 :Region (⟨3/20,1/5⟩:QBox) (⟨9/20,1/2⟩:QBox) .base .linear :=by
  exact tree_sound (t:=(Tree.l Tree.tip Tree.tip)) (n:=0) (i:=.base) (j:=.linear) (X:=(⟨3/20,1/5⟩:QBox)) (Y:=(⟨9/20,1/2⟩:QBox)) (by decide +kernel : checkTree 0 .base .linear (Tree.l Tree.tip Tree.tip) (⟨3/20,1/5⟩:QBox) (⟨9/20,1/2⟩:QBox)=true)
#print axioms RecoveredArcBatch069


end FranklRecovery.ArcData
