import RecoveredArcTree
open FranklMaxCert FranklRecovery.ArcBox FranklRecovery.Scalar
set_option maxRecDepth 100000
set_option maxHeartbeats 70000000
namespace FranklRecovery.ArcData
theorem RecoveredArcBatch020 :Region (⟨1/320,1/160⟩:QBox) (⟨69/160,7/16⟩:QBox) .base .linear :=by
  exact tree_sound (t:=Tree.tip) (n:=0) (i:=.base) (j:=.linear) (X:=(⟨1/320,1/160⟩:QBox)) (Y:=(⟨69/160,7/16⟩:QBox)) (by decide +kernel : checkTree 0 .base .linear Tree.tip (⟨1/320,1/160⟩:QBox) (⟨69/160,7/16⟩:QBox)=true)
#print axioms RecoveredArcBatch020


theorem RecoveredArcBatch021 :Region (⟨1/160,1/80⟩:QBox) (⟨17/40,7/16⟩:QBox) .base .linear :=by
  exact tree_sound (t:=(Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip))) (n:=0) (i:=.base) (j:=.linear) (X:=(⟨1/160,1/80⟩:QBox)) (Y:=(⟨17/40,7/16⟩:QBox)) (by decide +kernel : checkTree 0 .base .linear (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) (⟨1/160,1/80⟩:QBox) (⟨17/40,7/16⟩:QBox)=true)
#print axioms RecoveredArcBatch021


theorem RecoveredArcBatch022 :Region (⟨0,1/320⟩:QBox) (⟨7/16,141/320⟩:QBox) .base .linear :=by
  exact tree_sound (t:=(Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip)) (n:=0) (i:=.base) (j:=.linear) (X:=(⟨0,1/320⟩:QBox)) (Y:=(⟨7/16,141/320⟩:QBox)) (by decide +kernel : checkTree 0 .base .linear (Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip) (⟨0,1/320⟩:QBox) (⟨7/16,141/320⟩:QBox)=true)
#print axioms RecoveredArcBatch022


theorem RecoveredArcBatch023 :Region (⟨0,1/320⟩:QBox) (⟨141/320,71/160⟩:QBox) .base .linear :=by
  exact tree_sound (t:=(Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip)) (n:=0) (i:=.base) (j:=.linear) (X:=(⟨0,1/320⟩:QBox)) (Y:=(⟨141/320,71/160⟩:QBox)) (by decide +kernel : checkTree 0 .base .linear (Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip) (⟨0,1/320⟩:QBox) (⟨141/320,71/160⟩:QBox)=true)
#print axioms RecoveredArcBatch023


theorem RecoveredArcBatch024 :Region (⟨1/320,1/160⟩:QBox) (⟨7/16,71/160⟩:QBox) .base .linear :=by
  exact tree_sound (t:=Tree.tip) (n:=0) (i:=.base) (j:=.linear) (X:=(⟨1/320,1/160⟩:QBox)) (Y:=(⟨7/16,71/160⟩:QBox)) (by decide +kernel : checkTree 0 .base .linear Tree.tip (⟨1/320,1/160⟩:QBox) (⟨7/16,71/160⟩:QBox)=true)
#print axioms RecoveredArcBatch024


end FranklRecovery.ArcData
