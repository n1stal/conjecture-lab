import RecoveredArcTree
open FranklMaxCert FranklRecovery.ArcBox FranklRecovery.Scalar
set_option maxRecDepth 100000
set_option maxHeartbeats 70000000
namespace FranklRecovery.ArcData
theorem RecoveredArcBatch076 :Region (⟨13/40,7/20⟩:QBox) (⟨2/5,9/20⟩:QBox) .base .linear :=by
  exact tree_sound (t:=(Tree.r (Tree.l (Tree.r Tree.tip Tree.tip) (Tree.r Tree.tip Tree.tip)) (Tree.l Tree.tip Tree.tip))) (n:=0) (i:=.base) (j:=.linear) (X:=(⟨13/40,7/20⟩:QBox)) (Y:=(⟨2/5,9/20⟩:QBox)) (by decide +kernel : checkTree 0 .base .linear (Tree.r (Tree.l (Tree.r Tree.tip Tree.tip) (Tree.r Tree.tip Tree.tip)) (Tree.l Tree.tip Tree.tip)) (⟨13/40,7/20⟩:QBox) (⟨2/5,9/20⟩:QBox)=true)
#print axioms RecoveredArcBatch076


theorem RecoveredArcBatch077 :Region (⟨3/10,7/20⟩:QBox) (⟨9/20,1/2⟩:QBox) .base .linear :=by
  exact tree_sound (t:=(Tree.l (Tree.r Tree.tip Tree.tip) (Tree.r (Tree.l Tree.tip Tree.tip) Tree.tip))) (n:=0) (i:=.base) (j:=.linear) (X:=(⟨3/10,7/20⟩:QBox)) (Y:=(⟨9/20,1/2⟩:QBox)) (by decide +kernel : checkTree 0 .base .linear (Tree.l (Tree.r Tree.tip Tree.tip) (Tree.r (Tree.l Tree.tip Tree.tip) Tree.tip)) (⟨3/10,7/20⟩:QBox) (⟨9/20,1/2⟩:QBox)=true)
#print axioms RecoveredArcBatch077


theorem RecoveredArcBatch078 :Region (⟨7/20,3/8⟩:QBox) (⟨2/5,17/40⟩:QBox) .base .linear :=by
  exact tree_sound (t:=(Tree.l (Tree.r Tree.tip Tree.tip) (Tree.r Tree.tip Tree.tip))) (n:=0) (i:=.base) (j:=.linear) (X:=(⟨7/20,3/8⟩:QBox)) (Y:=(⟨2/5,17/40⟩:QBox)) (by decide +kernel : checkTree 0 .base .linear (Tree.l (Tree.r Tree.tip Tree.tip) (Tree.r Tree.tip Tree.tip)) (⟨7/20,3/8⟩:QBox) (⟨2/5,17/40⟩:QBox)=true)
#print axioms RecoveredArcBatch078


end FranklRecovery.ArcData
