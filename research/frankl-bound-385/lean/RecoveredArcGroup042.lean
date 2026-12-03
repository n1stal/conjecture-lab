import RecoveredArcTree
open FranklMaxCert FranklRecovery.ArcBox FranklRecovery.Scalar
set_option maxRecDepth 100000
set_option maxHeartbeats 70000000
namespace FranklRecovery.ArcData
theorem RecoveredArcBatch169 :Region (⟨0,1/320⟩:QBox) (⟨7521/12800,3773/6400⟩:QBox) .base .arc :=by
  exact tree_sound (t:=(Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip)) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨0,1/320⟩:QBox)) (Y:=(⟨7521/12800,3773/6400⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc (Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip) (⟨0,1/320⟩:QBox) (⟨7521/12800,3773/6400⟩:QBox)=true)
#print axioms RecoveredArcBatch169


theorem RecoveredArcBatch170 :Region (⟨1/320,1/160⟩:QBox) (⟨937/1600,3773/6400⟩:QBox) .base .arc :=by
  exact tree_sound (t:=Tree.tip) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨1/320,1/160⟩:QBox)) (Y:=(⟨937/1600,3773/6400⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc Tree.tip (⟨1/320,1/160⟩:QBox) (⟨937/1600,3773/6400⟩:QBox)=true)
#print axioms RecoveredArcBatch170


theorem RecoveredArcBatch171 :Region (⟨0,1/320⟩:QBox) (⟨3773/6400,7571/12800⟩:QBox) .base .arc :=by
  exact tree_sound (t:=(Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip)) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨0,1/320⟩:QBox)) (Y:=(⟨3773/6400,7571/12800⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc (Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip) (⟨0,1/320⟩:QBox) (⟨3773/6400,7571/12800⟩:QBox)=true)
#print axioms RecoveredArcBatch171


theorem RecoveredArcBatch172 :Region (⟨0,1/320⟩:QBox) (⟨7571/12800,1899/3200⟩:QBox) .base .arc :=by
  exact tree_sound (t:=(Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip)) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨0,1/320⟩:QBox)) (Y:=(⟨7571/12800,1899/3200⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc (Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip) (⟨0,1/320⟩:QBox) (⟨7571/12800,1899/3200⟩:QBox)=true)
#print axioms RecoveredArcBatch172


end FranklRecovery.ArcData
