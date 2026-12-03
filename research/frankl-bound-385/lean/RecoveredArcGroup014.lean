import RecoveredArcTree
open FranklMaxCert FranklRecovery.ArcBox FranklRecovery.Scalar
set_option maxRecDepth 100000
set_option maxHeartbeats 70000000
namespace FranklRecovery.ArcData
theorem RecoveredArcBatch057 :Region (⟨0,1/320⟩:QBox) (⟨79/160,159/320⟩:QBox) .base .linear :=by
  exact tree_sound (t:=(Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip)) (n:=0) (i:=.base) (j:=.linear) (X:=(⟨0,1/320⟩:QBox)) (Y:=(⟨79/160,159/320⟩:QBox)) (by decide +kernel : checkTree 0 .base .linear (Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip) (⟨0,1/320⟩:QBox) (⟨79/160,159/320⟩:QBox)=true)
#print axioms RecoveredArcBatch057


theorem RecoveredArcBatch058 :Region (⟨0,1/320⟩:QBox) (⟨159/320,1/2⟩:QBox) .base .linear :=by
  exact tree_sound (t:=(Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip)) (n:=0) (i:=.base) (j:=.linear) (X:=(⟨0,1/320⟩:QBox)) (Y:=(⟨159/320,1/2⟩:QBox)) (by decide +kernel : checkTree 0 .base .linear (Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip) (⟨0,1/320⟩:QBox) (⟨159/320,1/2⟩:QBox)=true)
#print axioms RecoveredArcBatch058


theorem RecoveredArcBatch059 :Region (⟨1/320,1/160⟩:QBox) (⟨79/160,1/2⟩:QBox) .base .linear :=by
  exact tree_sound (t:=Tree.tip) (n:=0) (i:=.base) (j:=.linear) (X:=(⟨1/320,1/160⟩:QBox)) (Y:=(⟨79/160,1/2⟩:QBox)) (by decide +kernel : checkTree 0 .base .linear Tree.tip (⟨1/320,1/160⟩:QBox) (⟨79/160,1/2⟩:QBox)=true)
#print axioms RecoveredArcBatch059


theorem RecoveredArcBatch060 :Region (⟨1/160,1/80⟩:QBox) (⟨39/80,1/2⟩:QBox) .base .linear :=by
  exact tree_sound (t:=Tree.tip) (n:=0) (i:=.base) (j:=.linear) (X:=(⟨1/160,1/80⟩:QBox)) (Y:=(⟨39/80,1/2⟩:QBox)) (by decide +kernel : checkTree 0 .base .linear Tree.tip (⟨1/160,1/80⟩:QBox) (⟨39/80,1/2⟩:QBox)=true)
#print axioms RecoveredArcBatch060


theorem RecoveredArcBatch061 :Region (⟨1/80,1/40⟩:QBox) (⟨19/40,1/2⟩:QBox) .base .linear :=by
  exact tree_sound (t:=(Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip))) (n:=0) (i:=.base) (j:=.linear) (X:=(⟨1/80,1/40⟩:QBox)) (Y:=(⟨19/40,1/2⟩:QBox)) (by decide +kernel : checkTree 0 .base .linear (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) (⟨1/80,1/40⟩:QBox) (⟨19/40,1/2⟩:QBox)=true)
#print axioms RecoveredArcBatch061


end FranklRecovery.ArcData
