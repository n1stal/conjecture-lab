import RecoveredArcTree
open FranklMaxCert FranklRecovery.ArcBox FranklRecovery.Scalar
set_option maxRecDepth 100000
set_option maxHeartbeats 70000000
namespace FranklRecovery.ArcData
theorem RecoveredArcBatch173 :Region (⟨1/320,1/160⟩:QBox) (⟨3773/6400,1899/3200⟩:QBox) .base .arc :=by
  exact tree_sound (t:=Tree.tip) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨1/320,1/160⟩:QBox)) (Y:=(⟨3773/6400,1899/3200⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc Tree.tip (⟨1/320,1/160⟩:QBox) (⟨3773/6400,1899/3200⟩:QBox)=true)
#print axioms RecoveredArcBatch173


theorem RecoveredArcBatch174 :Region (⟨1/160,1/80⟩:QBox) (⟨937/1600,1899/3200⟩:QBox) .base .arc :=by
  exact tree_sound (t:=Tree.tip) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨1/160,1/80⟩:QBox)) (Y:=(⟨937/1600,1899/3200⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc Tree.tip (⟨1/160,1/80⟩:QBox) (⟨937/1600,1899/3200⟩:QBox)=true)
#print axioms RecoveredArcBatch174


theorem RecoveredArcBatch175 :Region (⟨0,1/320⟩:QBox) (⟨1899/3200,7621/12800⟩:QBox) .base .arc :=by
  exact tree_sound (t:=(Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip)) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨0,1/320⟩:QBox)) (Y:=(⟨1899/3200,7621/12800⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc (Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip) (⟨0,1/320⟩:QBox) (⟨1899/3200,7621/12800⟩:QBox)=true)
#print axioms RecoveredArcBatch175


theorem RecoveredArcBatch176 :Region (⟨0,1/320⟩:QBox) (⟨7621/12800,3823/6400⟩:QBox) .base .arc :=by
  exact tree_sound (t:=(Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip)) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨0,1/320⟩:QBox)) (Y:=(⟨7621/12800,3823/6400⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc (Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip) (⟨0,1/320⟩:QBox) (⟨7621/12800,3823/6400⟩:QBox)=true)
#print axioms RecoveredArcBatch176


theorem RecoveredArcBatch177 :Region (⟨1/320,1/160⟩:QBox) (⟨1899/3200,3823/6400⟩:QBox) .base .arc :=by
  exact tree_sound (t:=Tree.tip) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨1/320,1/160⟩:QBox)) (Y:=(⟨1899/3200,3823/6400⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc Tree.tip (⟨1/320,1/160⟩:QBox) (⟨1899/3200,3823/6400⟩:QBox)=true)
#print axioms RecoveredArcBatch177


end FranklRecovery.ArcData
