import RecoveredArcTree
open FranklMaxCert FranklRecovery.ArcBox FranklRecovery.Scalar
set_option maxRecDepth 100000
set_option maxHeartbeats 70000000
namespace FranklRecovery.ArcData
theorem RecoveredArcBatch209 :Region (⟨0,1/320⟩:QBox) (⟨4023/6400,8071/12800⟩:QBox) .base .arc :=by
  exact tree_sound (t:=(Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip)) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨0,1/320⟩:QBox)) (Y:=(⟨4023/6400,8071/12800⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc (Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip) (⟨0,1/320⟩:QBox) (⟨4023/6400,8071/12800⟩:QBox)=true)
#print axioms RecoveredArcBatch209


theorem RecoveredArcBatch210 :Region (⟨0,1/320⟩:QBox) (⟨8071/12800,253/400⟩:QBox) .base .arc :=by
  exact tree_sound (t:=(Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip)) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨0,1/320⟩:QBox)) (Y:=(⟨8071/12800,253/400⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc (Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip) (⟨0,1/320⟩:QBox) (⟨8071/12800,253/400⟩:QBox)=true)
#print axioms RecoveredArcBatch210


theorem RecoveredArcBatch211 :Region (⟨1/320,1/160⟩:QBox) (⟨4023/6400,253/400⟩:QBox) .base .arc :=by
  exact tree_sound (t:=Tree.tip) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨1/320,1/160⟩:QBox)) (Y:=(⟨4023/6400,253/400⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc Tree.tip (⟨1/320,1/160⟩:QBox) (⟨4023/6400,253/400⟩:QBox)=true)
#print axioms RecoveredArcBatch211


theorem RecoveredArcBatch212 :Region (⟨1/160,1/80⟩:QBox) (⟨1999/3200,253/400⟩:QBox) .base .arc :=by
  exact tree_sound (t:=Tree.tip) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨1/160,1/80⟩:QBox)) (Y:=(⟨1999/3200,253/400⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc Tree.tip (⟨1/160,1/80⟩:QBox) (⟨1999/3200,253/400⟩:QBox)=true)
#print axioms RecoveredArcBatch212


theorem RecoveredArcBatch213 :Region (⟨1/80,1/40⟩:QBox) (⟨987/1600,253/400⟩:QBox) .base .arc :=by
  exact tree_sound (t:=Tree.tip) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨1/80,1/40⟩:QBox)) (Y:=(⟨987/1600,253/400⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc Tree.tip (⟨1/80,1/40⟩:QBox) (⟨987/1600,253/400⟩:QBox)=true)
#print axioms RecoveredArcBatch213


end FranklRecovery.ArcData
