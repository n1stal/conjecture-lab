import RecoveredArcTree
open FranklMaxCert FranklRecovery.ArcBox FranklRecovery.Scalar
set_option maxRecDepth 100000
set_option maxHeartbeats 70000000
namespace FranklRecovery.ArcData
theorem RecoveredArcBatch272 :Region (⟨0,1/320⟩:QBox) (⟨4423/6400,8871/12800⟩:QBox) .base .arc :=by
  exact tree_sound (t:=(Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip)) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨0,1/320⟩:QBox)) (Y:=(⟨4423/6400,8871/12800⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc (Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip) (⟨0,1/320⟩:QBox) (⟨4423/6400,8871/12800⟩:QBox)=true)
#print axioms RecoveredArcBatch272


theorem RecoveredArcBatch273 :Region (⟨0,1/320⟩:QBox) (⟨8871/12800,139/200⟩:QBox) .base .arc :=by
  exact tree_sound (t:=(Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip)) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨0,1/320⟩:QBox)) (Y:=(⟨8871/12800,139/200⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc (Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip) (⟨0,1/320⟩:QBox) (⟨8871/12800,139/200⟩:QBox)=true)
#print axioms RecoveredArcBatch273


theorem RecoveredArcBatch274 :Region (⟨1/320,1/160⟩:QBox) (⟨4423/6400,139/200⟩:QBox) .base .arc :=by
  exact tree_sound (t:=Tree.tip) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨1/320,1/160⟩:QBox)) (Y:=(⟨4423/6400,139/200⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc Tree.tip (⟨1/320,1/160⟩:QBox) (⟨4423/6400,139/200⟩:QBox)=true)
#print axioms RecoveredArcBatch274


theorem RecoveredArcBatch275 :Region (⟨1/160,1/80⟩:QBox) (⟨2199/3200,139/200⟩:QBox) .base .arc :=by
  exact tree_sound (t:=Tree.tip) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨1/160,1/80⟩:QBox)) (Y:=(⟨2199/3200,139/200⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc Tree.tip (⟨1/160,1/80⟩:QBox) (⟨2199/3200,139/200⟩:QBox)=true)
#print axioms RecoveredArcBatch275


theorem RecoveredArcBatch276 :Region (⟨1/80,1/40⟩:QBox) (⟨1087/1600,139/200⟩:QBox) .base .arc :=by
  exact tree_sound (t:=Tree.tip) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨1/80,1/40⟩:QBox)) (Y:=(⟨1087/1600,139/200⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc Tree.tip (⟨1/80,1/40⟩:QBox) (⟨1087/1600,139/200⟩:QBox)=true)
#print axioms RecoveredArcBatch276


theorem RecoveredArcBatch277 :Region (⟨1/40,1/20⟩:QBox) (⟨531/800,139/200⟩:QBox) .base .arc :=by
  exact tree_sound (t:=(Tree.r Tree.tip Tree.tip)) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨1/40,1/20⟩:QBox)) (Y:=(⟨531/800,139/200⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc (Tree.r Tree.tip Tree.tip) (⟨1/40,1/20⟩:QBox) (⟨531/800,139/200⟩:QBox)=true)
#print axioms RecoveredArcBatch277


end FranklRecovery.ArcData
