import RecoveredArcTree
open FranklMaxCert FranklRecovery.ArcBox FranklRecovery.Scalar
set_option maxRecDepth 100000
set_option maxHeartbeats 70000000
namespace FranklRecovery.ArcData
theorem RecoveredArcBatch052 :Region (⟨1/320,1/160⟩:QBox) (⟨77/160,39/80⟩:QBox) .base .linear :=by
  exact tree_sound (t:=Tree.tip) (n:=0) (i:=.base) (j:=.linear) (X:=(⟨1/320,1/160⟩:QBox)) (Y:=(⟨77/160,39/80⟩:QBox)) (by decide +kernel : checkTree 0 .base .linear Tree.tip (⟨1/320,1/160⟩:QBox) (⟨77/160,39/80⟩:QBox)=true)
#print axioms RecoveredArcBatch052


theorem RecoveredArcBatch053 :Region (⟨1/160,1/80⟩:QBox) (⟨19/40,39/80⟩:QBox) .base .linear :=by
  exact tree_sound (t:=(Tree.r (Tree.l Tree.tip Tree.tip) Tree.tip)) (n:=0) (i:=.base) (j:=.linear) (X:=(⟨1/160,1/80⟩:QBox)) (Y:=(⟨19/40,39/80⟩:QBox)) (by decide +kernel : checkTree 0 .base .linear (Tree.r (Tree.l Tree.tip Tree.tip) Tree.tip) (⟨1/160,1/80⟩:QBox) (⟨19/40,39/80⟩:QBox)=true)
#print axioms RecoveredArcBatch053


theorem RecoveredArcBatch054 :Region (⟨0,1/320⟩:QBox) (⟨39/80,157/320⟩:QBox) .base .linear :=by
  exact tree_sound (t:=(Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip)) (n:=0) (i:=.base) (j:=.linear) (X:=(⟨0,1/320⟩:QBox)) (Y:=(⟨39/80,157/320⟩:QBox)) (by decide +kernel : checkTree 0 .base .linear (Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip) (⟨0,1/320⟩:QBox) (⟨39/80,157/320⟩:QBox)=true)
#print axioms RecoveredArcBatch054


theorem RecoveredArcBatch055 :Region (⟨0,1/320⟩:QBox) (⟨157/320,79/160⟩:QBox) .base .linear :=by
  exact tree_sound (t:=(Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip)) (n:=0) (i:=.base) (j:=.linear) (X:=(⟨0,1/320⟩:QBox)) (Y:=(⟨157/320,79/160⟩:QBox)) (by decide +kernel : checkTree 0 .base .linear (Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip) (⟨0,1/320⟩:QBox) (⟨157/320,79/160⟩:QBox)=true)
#print axioms RecoveredArcBatch055


theorem RecoveredArcBatch056 :Region (⟨1/320,1/160⟩:QBox) (⟨39/80,79/160⟩:QBox) .base .linear :=by
  exact tree_sound (t:=Tree.tip) (n:=0) (i:=.base) (j:=.linear) (X:=(⟨1/320,1/160⟩:QBox)) (Y:=(⟨39/80,79/160⟩:QBox)) (by decide +kernel : checkTree 0 .base .linear Tree.tip (⟨1/320,1/160⟩:QBox) (⟨39/80,79/160⟩:QBox)=true)
#print axioms RecoveredArcBatch056


end FranklRecovery.ArcData
