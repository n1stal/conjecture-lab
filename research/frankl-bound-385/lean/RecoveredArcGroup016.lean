import RecoveredArcTree
open FranklMaxCert FranklRecovery.ArcBox FranklRecovery.Scalar
set_option maxRecDepth 100000
set_option maxHeartbeats 70000000
namespace FranklRecovery.ArcData
theorem RecoveredArcBatch065 :Region (⟨1/20,1/10⟩:QBox) (⟨9/20,1/2⟩:QBox) .base .linear :=by
  exact tree_sound (t:=(Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) (Tree.r (Tree.l Tree.tip Tree.tip) Tree.tip))) (n:=0) (i:=.base) (j:=.linear) (X:=(⟨1/20,1/10⟩:QBox)) (Y:=(⟨9/20,1/2⟩:QBox)) (by decide +kernel : checkTree 0 .base .linear (Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) (Tree.r (Tree.l Tree.tip Tree.tip) Tree.tip)) (⟨1/20,1/10⟩:QBox) (⟨9/20,1/2⟩:QBox)=true)
#print axioms RecoveredArcBatch065


theorem RecoveredArcBatch066 :Region (⟨1/10,3/20⟩:QBox) (⟨2/5,9/20⟩:QBox) .base .linear :=by
  exact tree_sound (t:=(Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) (Tree.r (Tree.l Tree.tip Tree.tip) Tree.tip))) (n:=0) (i:=.base) (j:=.linear) (X:=(⟨1/10,3/20⟩:QBox)) (Y:=(⟨2/5,9/20⟩:QBox)) (by decide +kernel : checkTree 0 .base .linear (Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) (Tree.r (Tree.l Tree.tip Tree.tip) Tree.tip)) (⟨1/10,3/20⟩:QBox) (⟨2/5,9/20⟩:QBox)=true)
#print axioms RecoveredArcBatch066


end FranklRecovery.ArcData
