import RecoveredArcTree
open FranklMaxCert FranklRecovery.ArcBox FranklRecovery.Scalar
set_option maxRecDepth 100000
set_option maxHeartbeats 70000000
namespace FranklRecovery.ArcData
theorem RecoveredArcBatch073 :Region (⟨11/40,3/10⟩:QBox) (⟨2/5,9/20⟩:QBox) .base .linear :=by
  exact tree_sound (t:=(Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip))) (n:=0) (i:=.base) (j:=.linear) (X:=(⟨11/40,3/10⟩:QBox)) (Y:=(⟨2/5,9/20⟩:QBox)) (by decide +kernel : checkTree 0 .base .linear (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) (⟨11/40,3/10⟩:QBox) (⟨2/5,9/20⟩:QBox)=true)
#print axioms RecoveredArcBatch073


theorem RecoveredArcBatch074 :Region (⟨1/4,3/10⟩:QBox) (⟨9/20,1/2⟩:QBox) .base .linear :=by
  exact tree_sound (t:=(Tree.l (Tree.r Tree.tip Tree.tip) (Tree.r Tree.tip Tree.tip))) (n:=0) (i:=.base) (j:=.linear) (X:=(⟨1/4,3/10⟩:QBox)) (Y:=(⟨9/20,1/2⟩:QBox)) (by decide +kernel : checkTree 0 .base .linear (Tree.l (Tree.r Tree.tip Tree.tip) (Tree.r Tree.tip Tree.tip)) (⟨1/4,3/10⟩:QBox) (⟨9/20,1/2⟩:QBox)=true)
#print axioms RecoveredArcBatch074


theorem RecoveredArcBatch075 :Region (⟨3/10,13/40⟩:QBox) (⟨2/5,9/20⟩:QBox) .base .linear :=by
  exact tree_sound (t:=(Tree.r (Tree.l (Tree.r Tree.tip Tree.tip) (Tree.r Tree.tip Tree.tip)) (Tree.l Tree.tip Tree.tip))) (n:=0) (i:=.base) (j:=.linear) (X:=(⟨3/10,13/40⟩:QBox)) (Y:=(⟨2/5,9/20⟩:QBox)) (by decide +kernel : checkTree 0 .base .linear (Tree.r (Tree.l (Tree.r Tree.tip Tree.tip) (Tree.r Tree.tip Tree.tip)) (Tree.l Tree.tip Tree.tip)) (⟨3/10,13/40⟩:QBox) (⟨2/5,9/20⟩:QBox)=true)
#print axioms RecoveredArcBatch075


end FranklRecovery.ArcData
