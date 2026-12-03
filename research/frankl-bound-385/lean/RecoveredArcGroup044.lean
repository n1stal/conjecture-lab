import RecoveredArcTree
open FranklMaxCert FranklRecovery.ArcBox FranklRecovery.Scalar
set_option maxRecDepth 100000
set_option maxHeartbeats 70000000
namespace FranklRecovery.ArcData
theorem RecoveredArcBatch178 :Region (⟨0,1/320⟩:QBox) (⟨3823/6400,7671/12800⟩:QBox) .base .arc :=by
  exact tree_sound (t:=(Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip)) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨0,1/320⟩:QBox)) (Y:=(⟨3823/6400,7671/12800⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc (Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip) (⟨0,1/320⟩:QBox) (⟨3823/6400,7671/12800⟩:QBox)=true)
#print axioms RecoveredArcBatch178


theorem RecoveredArcBatch179 :Region (⟨0,1/320⟩:QBox) (⟨7671/12800,481/800⟩:QBox) .base .arc :=by
  exact tree_sound (t:=(Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip)) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨0,1/320⟩:QBox)) (Y:=(⟨7671/12800,481/800⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc (Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip) (⟨0,1/320⟩:QBox) (⟨7671/12800,481/800⟩:QBox)=true)
#print axioms RecoveredArcBatch179


theorem RecoveredArcBatch180 :Region (⟨1/320,1/160⟩:QBox) (⟨3823/6400,481/800⟩:QBox) .base .arc :=by
  exact tree_sound (t:=Tree.tip) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨1/320,1/160⟩:QBox)) (Y:=(⟨3823/6400,481/800⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc Tree.tip (⟨1/320,1/160⟩:QBox) (⟨3823/6400,481/800⟩:QBox)=true)
#print axioms RecoveredArcBatch180


theorem RecoveredArcBatch181 :Region (⟨1/160,1/80⟩:QBox) (⟨1899/3200,481/800⟩:QBox) .base .arc :=by
  exact tree_sound (t:=Tree.tip) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨1/160,1/80⟩:QBox)) (Y:=(⟨1899/3200,481/800⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc Tree.tip (⟨1/160,1/80⟩:QBox) (⟨1899/3200,481/800⟩:QBox)=true)
#print axioms RecoveredArcBatch181


theorem RecoveredArcBatch182 :Region (⟨1/80,1/40⟩:QBox) (⟨937/1600,481/800⟩:QBox) .base .arc :=by
  exact tree_sound (t:=Tree.tip) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨1/80,1/40⟩:QBox)) (Y:=(⟨937/1600,481/800⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc Tree.tip (⟨1/80,1/40⟩:QBox) (⟨937/1600,481/800⟩:QBox)=true)
#print axioms RecoveredArcBatch182


end FranklRecovery.ArcData
