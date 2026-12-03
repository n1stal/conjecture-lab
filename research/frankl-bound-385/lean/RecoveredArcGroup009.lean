import RecoveredArcTree
open FranklMaxCert FranklRecovery.ArcBox FranklRecovery.Scalar
set_option maxRecDepth 100000
set_option maxHeartbeats 70000000
namespace FranklRecovery.ArcData
theorem RecoveredArcBatch036 :Region (⟨0,1/320⟩:QBox) (⟨147/320,37/80⟩:QBox) .base .linear :=by
  exact tree_sound (t:=(Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip)) (n:=0) (i:=.base) (j:=.linear) (X:=(⟨0,1/320⟩:QBox)) (Y:=(⟨147/320,37/80⟩:QBox)) (by decide +kernel : checkTree 0 .base .linear (Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip) (⟨0,1/320⟩:QBox) (⟨147/320,37/80⟩:QBox)=true)
#print axioms RecoveredArcBatch036


theorem RecoveredArcBatch037 :Region (⟨1/320,1/160⟩:QBox) (⟨73/160,37/80⟩:QBox) .base .linear :=by
  exact tree_sound (t:=Tree.tip) (n:=0) (i:=.base) (j:=.linear) (X:=(⟨1/320,1/160⟩:QBox)) (Y:=(⟨73/160,37/80⟩:QBox)) (by decide +kernel : checkTree 0 .base .linear Tree.tip (⟨1/320,1/160⟩:QBox) (⟨73/160,37/80⟩:QBox)=true)
#print axioms RecoveredArcBatch037


theorem RecoveredArcBatch038 :Region (⟨1/160,1/80⟩:QBox) (⟨9/20,37/80⟩:QBox) .base .linear :=by
  exact tree_sound (t:=(Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip))) (n:=0) (i:=.base) (j:=.linear) (X:=(⟨1/160,1/80⟩:QBox)) (Y:=(⟨9/20,37/80⟩:QBox)) (by decide +kernel : checkTree 0 .base .linear (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) (⟨1/160,1/80⟩:QBox) (⟨9/20,37/80⟩:QBox)=true)
#print axioms RecoveredArcBatch038


theorem RecoveredArcBatch039 :Region (⟨0,1/320⟩:QBox) (⟨37/80,149/320⟩:QBox) .base .linear :=by
  exact tree_sound (t:=(Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip)) (n:=0) (i:=.base) (j:=.linear) (X:=(⟨0,1/320⟩:QBox)) (Y:=(⟨37/80,149/320⟩:QBox)) (by decide +kernel : checkTree 0 .base .linear (Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip) (⟨0,1/320⟩:QBox) (⟨37/80,149/320⟩:QBox)=true)
#print axioms RecoveredArcBatch039


end FranklRecovery.ArcData
