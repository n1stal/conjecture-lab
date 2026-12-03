import RecoveredArcTree
open FranklMaxCert FranklRecovery.ArcBox FranklRecovery.Scalar
set_option maxRecDepth 100000
set_option maxHeartbeats 70000000
namespace FranklRecovery.ArcData
theorem RecoveredArcBatch062 :Region (⟨1/40,1/20⟩:QBox) (⟨9/20,1/2⟩:QBox) .base .linear :=by
  exact tree_sound (t:=(Tree.r (Tree.l (Tree.r Tree.tip Tree.tip) Tree.tip) (Tree.l Tree.tip Tree.tip))) (n:=0) (i:=.base) (j:=.linear) (X:=(⟨1/40,1/20⟩:QBox)) (Y:=(⟨9/20,1/2⟩:QBox)) (by decide +kernel : checkTree 0 .base .linear (Tree.r (Tree.l (Tree.r Tree.tip Tree.tip) Tree.tip) (Tree.l Tree.tip Tree.tip)) (⟨1/40,1/20⟩:QBox) (⟨9/20,1/2⟩:QBox)=true)
#print axioms RecoveredArcBatch062


theorem RecoveredArcBatch063 :Region (⟨1/20,3/40⟩:QBox) (⟨2/5,9/20⟩:QBox) .base .linear :=by
  exact tree_sound (t:=(Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip))) (n:=0) (i:=.base) (j:=.linear) (X:=(⟨1/20,3/40⟩:QBox)) (Y:=(⟨2/5,9/20⟩:QBox)) (by decide +kernel : checkTree 0 .base .linear (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) (⟨1/20,3/40⟩:QBox) (⟨2/5,9/20⟩:QBox)=true)
#print axioms RecoveredArcBatch063


theorem RecoveredArcBatch064 :Region (⟨3/40,1/10⟩:QBox) (⟨2/5,9/20⟩:QBox) .base .linear :=by
  exact tree_sound (t:=(Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip))) (n:=0) (i:=.base) (j:=.linear) (X:=(⟨3/40,1/10⟩:QBox)) (Y:=(⟨2/5,9/20⟩:QBox)) (by decide +kernel : checkTree 0 .base .linear (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) (⟨3/40,1/10⟩:QBox) (⟨2/5,9/20⟩:QBox)=true)
#print axioms RecoveredArcBatch064


end FranklRecovery.ArcData
