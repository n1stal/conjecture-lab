import RecoveredArcTree
open FranklMaxCert FranklRecovery.ArcBox FranklRecovery.Scalar
set_option maxRecDepth 100000
set_option maxHeartbeats 70000000
namespace FranklRecovery.ArcData
theorem RecoveredArcBatch044 :Region (⟨1/320,1/160⟩:QBox) (⟨15/32,19/40⟩:QBox) .base .linear :=by
  exact tree_sound (t:=Tree.tip) (n:=0) (i:=.base) (j:=.linear) (X:=(⟨1/320,1/160⟩:QBox)) (Y:=(⟨15/32,19/40⟩:QBox)) (by decide +kernel : checkTree 0 .base .linear Tree.tip (⟨1/320,1/160⟩:QBox) (⟨15/32,19/40⟩:QBox)=true)
#print axioms RecoveredArcBatch044


theorem RecoveredArcBatch045 :Region (⟨1/160,1/80⟩:QBox) (⟨37/80,19/40⟩:QBox) .base .linear :=by
  exact tree_sound (t:=(Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip))) (n:=0) (i:=.base) (j:=.linear) (X:=(⟨1/160,1/80⟩:QBox)) (Y:=(⟨37/80,19/40⟩:QBox)) (by decide +kernel : checkTree 0 .base .linear (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) (⟨1/160,1/80⟩:QBox) (⟨37/80,19/40⟩:QBox)=true)
#print axioms RecoveredArcBatch045


theorem RecoveredArcBatch046 :Region (⟨1/80,1/40⟩:QBox) (⟨9/20,19/40⟩:QBox) .base .linear :=by
  exact tree_sound (t:=(Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip))) (n:=0) (i:=.base) (j:=.linear) (X:=(⟨1/80,1/40⟩:QBox)) (Y:=(⟨9/20,19/40⟩:QBox)) (by decide +kernel : checkTree 0 .base .linear (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) (⟨1/80,1/40⟩:QBox) (⟨9/20,19/40⟩:QBox)=true)
#print axioms RecoveredArcBatch046


theorem RecoveredArcBatch047 :Region (⟨0,1/320⟩:QBox) (⟨19/40,153/320⟩:QBox) .base .linear :=by
  exact tree_sound (t:=(Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip)) (n:=0) (i:=.base) (j:=.linear) (X:=(⟨0,1/320⟩:QBox)) (Y:=(⟨19/40,153/320⟩:QBox)) (by decide +kernel : checkTree 0 .base .linear (Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip) (⟨0,1/320⟩:QBox) (⟨19/40,153/320⟩:QBox)=true)
#print axioms RecoveredArcBatch047


end FranklRecovery.ArcData
