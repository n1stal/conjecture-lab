import RecoveredArcTree
open FranklMaxCert FranklRecovery.ArcBox FranklRecovery.Scalar
set_option maxRecDepth 100000
set_option maxHeartbeats 70000000
namespace FranklRecovery.ArcData
theorem RecoveredArcBatch250 :Region (⟨0,1/320⟩:QBox) (⟨4273/6400,8571/12800⟩:QBox) .base .arc :=by
  exact tree_sound (t:=(Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip)) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨0,1/320⟩:QBox)) (Y:=(⟨4273/6400,8571/12800⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc (Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip) (⟨0,1/320⟩:QBox) (⟨4273/6400,8571/12800⟩:QBox)=true)
#print axioms RecoveredArcBatch250


theorem RecoveredArcBatch251 :Region (⟨0,1/320⟩:QBox) (⟨8571/12800,2149/3200⟩:QBox) .base .arc :=by
  exact tree_sound (t:=(Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip)) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨0,1/320⟩:QBox)) (Y:=(⟨8571/12800,2149/3200⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc (Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip) (⟨0,1/320⟩:QBox) (⟨8571/12800,2149/3200⟩:QBox)=true)
#print axioms RecoveredArcBatch251


theorem RecoveredArcBatch252 :Region (⟨1/320,1/160⟩:QBox) (⟨4273/6400,2149/3200⟩:QBox) .base .arc :=by
  exact tree_sound (t:=Tree.tip) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨1/320,1/160⟩:QBox)) (Y:=(⟨4273/6400,2149/3200⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc Tree.tip (⟨1/320,1/160⟩:QBox) (⟨4273/6400,2149/3200⟩:QBox)=true)
#print axioms RecoveredArcBatch252


theorem RecoveredArcBatch253 :Region (⟨1/160,1/80⟩:QBox) (⟨531/800,2149/3200⟩:QBox) .base .arc :=by
  exact tree_sound (t:=Tree.tip) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨1/160,1/80⟩:QBox)) (Y:=(⟨531/800,2149/3200⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc Tree.tip (⟨1/160,1/80⟩:QBox) (⟨531/800,2149/3200⟩:QBox)=true)
#print axioms RecoveredArcBatch253


end FranklRecovery.ArcData
