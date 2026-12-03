import RecoveredArcTree
open FranklMaxCert FranklRecovery.ArcBox FranklRecovery.Scalar
set_option maxRecDepth 100000
set_option maxHeartbeats 70000000
namespace FranklRecovery.ArcData
theorem RecoveredArcBatch267 :Region (⟨1/320,1/160⟩:QBox) (⟨4373/6400,2199/3200⟩:QBox) .base .arc :=by
  exact tree_sound (t:=Tree.tip) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨1/320,1/160⟩:QBox)) (Y:=(⟨4373/6400,2199/3200⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc Tree.tip (⟨1/320,1/160⟩:QBox) (⟨4373/6400,2199/3200⟩:QBox)=true)
#print axioms RecoveredArcBatch267


theorem RecoveredArcBatch268 :Region (⟨1/160,1/80⟩:QBox) (⟨1087/1600,2199/3200⟩:QBox) .base .arc :=by
  exact tree_sound (t:=Tree.tip) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨1/160,1/80⟩:QBox)) (Y:=(⟨1087/1600,2199/3200⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc Tree.tip (⟨1/160,1/80⟩:QBox) (⟨1087/1600,2199/3200⟩:QBox)=true)
#print axioms RecoveredArcBatch268


theorem RecoveredArcBatch269 :Region (⟨0,1/320⟩:QBox) (⟨2199/3200,8821/12800⟩:QBox) .base .arc :=by
  exact tree_sound (t:=(Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip)) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨0,1/320⟩:QBox)) (Y:=(⟨2199/3200,8821/12800⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc (Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip) (⟨0,1/320⟩:QBox) (⟨2199/3200,8821/12800⟩:QBox)=true)
#print axioms RecoveredArcBatch269


theorem RecoveredArcBatch270 :Region (⟨0,1/320⟩:QBox) (⟨8821/12800,4423/6400⟩:QBox) .base .arc :=by
  exact tree_sound (t:=(Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip)) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨0,1/320⟩:QBox)) (Y:=(⟨8821/12800,4423/6400⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc (Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip) (⟨0,1/320⟩:QBox) (⟨8821/12800,4423/6400⟩:QBox)=true)
#print axioms RecoveredArcBatch270


theorem RecoveredArcBatch271 :Region (⟨1/320,1/160⟩:QBox) (⟨2199/3200,4423/6400⟩:QBox) .base .arc :=by
  exact tree_sound (t:=Tree.tip) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨1/320,1/160⟩:QBox)) (Y:=(⟨2199/3200,4423/6400⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc Tree.tip (⟨1/320,1/160⟩:QBox) (⟨2199/3200,4423/6400⟩:QBox)=true)
#print axioms RecoveredArcBatch271


end FranklRecovery.ArcData
