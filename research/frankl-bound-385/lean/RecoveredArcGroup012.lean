import RecoveredArcTree
open FranklMaxCert FranklRecovery.ArcBox FranklRecovery.Scalar
set_option maxRecDepth 100000
set_option maxHeartbeats 70000000
namespace FranklRecovery.ArcData
theorem RecoveredArcBatch048 :Region (⟨0,1/320⟩:QBox) (⟨153/320,77/160⟩:QBox) .base .linear :=by
  exact tree_sound (t:=(Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip)) (n:=0) (i:=.base) (j:=.linear) (X:=(⟨0,1/320⟩:QBox)) (Y:=(⟨153/320,77/160⟩:QBox)) (by decide +kernel : checkTree 0 .base .linear (Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip) (⟨0,1/320⟩:QBox) (⟨153/320,77/160⟩:QBox)=true)
#print axioms RecoveredArcBatch048


theorem RecoveredArcBatch049 :Region (⟨1/320,1/160⟩:QBox) (⟨19/40,77/160⟩:QBox) .base .linear :=by
  exact tree_sound (t:=Tree.tip) (n:=0) (i:=.base) (j:=.linear) (X:=(⟨1/320,1/160⟩:QBox)) (Y:=(⟨19/40,77/160⟩:QBox)) (by decide +kernel : checkTree 0 .base .linear Tree.tip (⟨1/320,1/160⟩:QBox) (⟨19/40,77/160⟩:QBox)=true)
#print axioms RecoveredArcBatch049


theorem RecoveredArcBatch050 :Region (⟨0,1/320⟩:QBox) (⟨77/160,31/64⟩:QBox) .base .linear :=by
  exact tree_sound (t:=(Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip)) (n:=0) (i:=.base) (j:=.linear) (X:=(⟨0,1/320⟩:QBox)) (Y:=(⟨77/160,31/64⟩:QBox)) (by decide +kernel : checkTree 0 .base .linear (Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip) (⟨0,1/320⟩:QBox) (⟨77/160,31/64⟩:QBox)=true)
#print axioms RecoveredArcBatch050


theorem RecoveredArcBatch051 :Region (⟨0,1/320⟩:QBox) (⟨31/64,39/80⟩:QBox) .base .linear :=by
  exact tree_sound (t:=(Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip)) (n:=0) (i:=.base) (j:=.linear) (X:=(⟨0,1/320⟩:QBox)) (Y:=(⟨31/64,39/80⟩:QBox)) (by decide +kernel : checkTree 0 .base .linear (Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip) (⟨0,1/320⟩:QBox) (⟨31/64,39/80⟩:QBox)=true)
#print axioms RecoveredArcBatch051


end FranklRecovery.ArcData
