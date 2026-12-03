import RecoveredArcTree
open FranklMaxCert FranklRecovery.ArcBox FranklRecovery.Scalar
set_option maxRecDepth 100000
set_option maxHeartbeats 70000000
namespace FranklRecovery.ArcData
theorem RecoveredArcBatch040 :Region (⟨0,1/320⟩:QBox) (⟨149/320,15/32⟩:QBox) .base .linear :=by
  exact tree_sound (t:=(Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip)) (n:=0) (i:=.base) (j:=.linear) (X:=(⟨0,1/320⟩:QBox)) (Y:=(⟨149/320,15/32⟩:QBox)) (by decide +kernel : checkTree 0 .base .linear (Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip) (⟨0,1/320⟩:QBox) (⟨149/320,15/32⟩:QBox)=true)
#print axioms RecoveredArcBatch040


theorem RecoveredArcBatch041 :Region (⟨1/320,1/160⟩:QBox) (⟨37/80,15/32⟩:QBox) .base .linear :=by
  exact tree_sound (t:=Tree.tip) (n:=0) (i:=.base) (j:=.linear) (X:=(⟨1/320,1/160⟩:QBox)) (Y:=(⟨37/80,15/32⟩:QBox)) (by decide +kernel : checkTree 0 .base .linear Tree.tip (⟨1/320,1/160⟩:QBox) (⟨37/80,15/32⟩:QBox)=true)
#print axioms RecoveredArcBatch041


theorem RecoveredArcBatch042 :Region (⟨0,1/320⟩:QBox) (⟨15/32,151/320⟩:QBox) .base .linear :=by
  exact tree_sound (t:=(Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip)) (n:=0) (i:=.base) (j:=.linear) (X:=(⟨0,1/320⟩:QBox)) (Y:=(⟨15/32,151/320⟩:QBox)) (by decide +kernel : checkTree 0 .base .linear (Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip) (⟨0,1/320⟩:QBox) (⟨15/32,151/320⟩:QBox)=true)
#print axioms RecoveredArcBatch042


theorem RecoveredArcBatch043 :Region (⟨0,1/320⟩:QBox) (⟨151/320,19/40⟩:QBox) .base .linear :=by
  exact tree_sound (t:=(Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip)) (n:=0) (i:=.base) (j:=.linear) (X:=(⟨0,1/320⟩:QBox)) (Y:=(⟨151/320,19/40⟩:QBox)) (by decide +kernel : checkTree 0 .base .linear (Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip) (⟨0,1/320⟩:QBox) (⟨151/320,19/40⟩:QBox)=true)
#print axioms RecoveredArcBatch043


end FranklRecovery.ArcData
