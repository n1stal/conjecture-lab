import RecoveredArcTree
open FranklMaxCert FranklRecovery.ArcBox FranklRecovery.Scalar
set_option maxRecDepth 100000
set_option maxHeartbeats 70000000
namespace FranklRecovery.ArcData
theorem RecoveredArcBatch070 :Region (⟨1/5,1/4⟩:QBox) (⟨2/5,9/20⟩:QBox) .base .linear :=by
  exact tree_sound (t:=(Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) Tree.tip) (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)))) (n:=0) (i:=.base) (j:=.linear) (X:=(⟨1/5,1/4⟩:QBox)) (Y:=(⟨2/5,9/20⟩:QBox)) (by decide +kernel : checkTree 0 .base .linear (Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) Tree.tip) (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip))) (⟨1/5,1/4⟩:QBox) (⟨2/5,9/20⟩:QBox)=true)
#print axioms RecoveredArcBatch070


theorem RecoveredArcBatch071 :Region (⟨1/5,1/4⟩:QBox) (⟨9/20,1/2⟩:QBox) .base .linear :=by
  exact tree_sound (t:=(Tree.l Tree.tip (Tree.r Tree.tip Tree.tip))) (n:=0) (i:=.base) (j:=.linear) (X:=(⟨1/5,1/4⟩:QBox)) (Y:=(⟨9/20,1/2⟩:QBox)) (by decide +kernel : checkTree 0 .base .linear (Tree.l Tree.tip (Tree.r Tree.tip Tree.tip)) (⟨1/5,1/4⟩:QBox) (⟨9/20,1/2⟩:QBox)=true)
#print axioms RecoveredArcBatch071


theorem RecoveredArcBatch072 :Region (⟨1/4,11/40⟩:QBox) (⟨2/5,9/20⟩:QBox) .base .linear :=by
  exact tree_sound (t:=(Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip))) (n:=0) (i:=.base) (j:=.linear) (X:=(⟨1/4,11/40⟩:QBox)) (Y:=(⟨2/5,9/20⟩:QBox)) (by decide +kernel : checkTree 0 .base .linear (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) (⟨1/4,11/40⟩:QBox) (⟨2/5,9/20⟩:QBox)=true)
#print axioms RecoveredArcBatch072


end FranklRecovery.ArcData
