import RecoveredArcTree
open FranklMaxCert FranklRecovery.ArcBox FranklRecovery.Scalar
set_option maxRecDepth 100000
set_option maxHeartbeats 70000000
namespace FranklRecovery.ArcData
theorem RecoveredArcBatch029 :Region (⟨1/80,1/40⟩:QBox) (⟨17/40,9/20⟩:QBox) .base .linear :=by
  exact tree_sound (t:=(Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip))) (n:=0) (i:=.base) (j:=.linear) (X:=(⟨1/80,1/40⟩:QBox)) (Y:=(⟨17/40,9/20⟩:QBox)) (by decide +kernel : checkTree 0 .base .linear (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) (⟨1/80,1/40⟩:QBox) (⟨17/40,9/20⟩:QBox)=true)
#print axioms RecoveredArcBatch029


theorem RecoveredArcBatch030 :Region (⟨1/40,1/20⟩:QBox) (⟨2/5,17/40⟩:QBox) .base .linear :=by
  exact tree_sound (t:=(Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) (Tree.r Tree.tip Tree.tip))) (n:=0) (i:=.base) (j:=.linear) (X:=(⟨1/40,1/20⟩:QBox)) (Y:=(⟨2/5,17/40⟩:QBox)) (by decide +kernel : checkTree 0 .base .linear (Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) (Tree.r Tree.tip Tree.tip)) (⟨1/40,1/20⟩:QBox) (⟨2/5,17/40⟩:QBox)=true)
#print axioms RecoveredArcBatch030


theorem RecoveredArcBatch031 :Region (⟨1/40,1/20⟩:QBox) (⟨17/40,9/20⟩:QBox) .base .linear :=by
  exact tree_sound (t:=(Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip)) (n:=0) (i:=.base) (j:=.linear) (X:=(⟨1/40,1/20⟩:QBox)) (Y:=(⟨17/40,9/20⟩:QBox)) (by decide +kernel : checkTree 0 .base .linear (Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip) (⟨1/40,1/20⟩:QBox) (⟨17/40,9/20⟩:QBox)=true)
#print axioms RecoveredArcBatch031


end FranklRecovery.ArcData
