import RecoveredArcTree
open FranklMaxCert FranklRecovery.ArcBox FranklRecovery.Scalar
set_option maxRecDepth 100000
set_option maxHeartbeats 70000000
namespace FranklRecovery.ArcData
theorem RecoveredArcBatch012 :Region (⟨1/320,1/160⟩:QBox) (⟨67/160,17/40⟩:QBox) .base .linear :=by
  exact tree_sound (t:=Tree.tip) (n:=0) (i:=.base) (j:=.linear) (X:=(⟨1/320,1/160⟩:QBox)) (Y:=(⟨67/160,17/40⟩:QBox)) (by decide +kernel : checkTree 0 .base .linear Tree.tip (⟨1/320,1/160⟩:QBox) (⟨67/160,17/40⟩:QBox)=true)
#print axioms RecoveredArcBatch012


theorem RecoveredArcBatch013 :Region (⟨1/160,1/80⟩:QBox) (⟨33/80,17/40⟩:QBox) .base .linear :=by
  exact tree_sound (t:=(Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip))) (n:=0) (i:=.base) (j:=.linear) (X:=(⟨1/160,1/80⟩:QBox)) (Y:=(⟨33/80,17/40⟩:QBox)) (by decide +kernel : checkTree 0 .base .linear (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) (⟨1/160,1/80⟩:QBox) (⟨33/80,17/40⟩:QBox)=true)
#print axioms RecoveredArcBatch013


theorem RecoveredArcBatch014 :Region (⟨1/80,1/40⟩:QBox) (⟨2/5,17/40⟩:QBox) .base .linear :=by
  exact tree_sound (t:=(Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip))) (n:=0) (i:=.base) (j:=.linear) (X:=(⟨1/80,1/40⟩:QBox)) (Y:=(⟨2/5,17/40⟩:QBox)) (by decide +kernel : checkTree 0 .base .linear (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) (⟨1/80,1/40⟩:QBox) (⟨2/5,17/40⟩:QBox)=true)
#print axioms RecoveredArcBatch014


theorem RecoveredArcBatch015 :Region (⟨0,1/320⟩:QBox) (⟨17/40,137/320⟩:QBox) .base .linear :=by
  exact tree_sound (t:=(Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip)) (n:=0) (i:=.base) (j:=.linear) (X:=(⟨0,1/320⟩:QBox)) (Y:=(⟨17/40,137/320⟩:QBox)) (by decide +kernel : checkTree 0 .base .linear (Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip) (⟨0,1/320⟩:QBox) (⟨17/40,137/320⟩:QBox)=true)
#print axioms RecoveredArcBatch015


end FranklRecovery.ArcData
