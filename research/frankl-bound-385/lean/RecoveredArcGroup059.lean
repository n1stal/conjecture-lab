import RecoveredArcTree
open FranklMaxCert FranklRecovery.ArcBox FranklRecovery.Scalar
set_option maxRecDepth 100000
set_option maxHeartbeats 70000000
namespace FranklRecovery.ArcData
theorem RecoveredArcBatch243 :Region (⟨1/320,1/160⟩:QBox) (⟨4223/6400,531/800⟩:QBox) .base .arc :=by
  exact tree_sound (t:=Tree.tip) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨1/320,1/160⟩:QBox)) (Y:=(⟨4223/6400,531/800⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc Tree.tip (⟨1/320,1/160⟩:QBox) (⟨4223/6400,531/800⟩:QBox)=true)
#print axioms RecoveredArcBatch243


theorem RecoveredArcBatch244 :Region (⟨1/160,1/80⟩:QBox) (⟨2099/3200,531/800⟩:QBox) .base .arc :=by
  exact tree_sound (t:=Tree.tip) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨1/160,1/80⟩:QBox)) (Y:=(⟨2099/3200,531/800⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc Tree.tip (⟨1/160,1/80⟩:QBox) (⟨2099/3200,531/800⟩:QBox)=true)
#print axioms RecoveredArcBatch244


theorem RecoveredArcBatch245 :Region (⟨1/80,1/40⟩:QBox) (⟨1037/1600,531/800⟩:QBox) .base .arc :=by
  exact tree_sound (t:=Tree.tip) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨1/80,1/40⟩:QBox)) (Y:=(⟨1037/1600,531/800⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc Tree.tip (⟨1/80,1/40⟩:QBox) (⟨1037/1600,531/800⟩:QBox)=true)
#print axioms RecoveredArcBatch245


theorem RecoveredArcBatch246 :Region (⟨1/40,1/20⟩:QBox) (⟨253/400,531/800⟩:QBox) .base .arc :=by
  exact tree_sound (t:=(Tree.r Tree.tip Tree.tip)) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨1/40,1/20⟩:QBox)) (Y:=(⟨253/400,531/800⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc (Tree.r Tree.tip Tree.tip) (⟨1/40,1/20⟩:QBox) (⟨253/400,531/800⟩:QBox)=true)
#print axioms RecoveredArcBatch246


theorem RecoveredArcBatch247 :Region (⟨0,1/320⟩:QBox) (⟨531/800,8521/12800⟩:QBox) .base .arc :=by
  exact tree_sound (t:=(Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip)) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨0,1/320⟩:QBox)) (Y:=(⟨531/800,8521/12800⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc (Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip) (⟨0,1/320⟩:QBox) (⟨531/800,8521/12800⟩:QBox)=true)
#print axioms RecoveredArcBatch247


theorem RecoveredArcBatch248 :Region (⟨0,1/320⟩:QBox) (⟨8521/12800,4273/6400⟩:QBox) .base .arc :=by
  exact tree_sound (t:=(Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip)) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨0,1/320⟩:QBox)) (Y:=(⟨8521/12800,4273/6400⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc (Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip) (⟨0,1/320⟩:QBox) (⟨8521/12800,4273/6400⟩:QBox)=true)
#print axioms RecoveredArcBatch248


theorem RecoveredArcBatch249 :Region (⟨1/320,1/160⟩:QBox) (⟨531/800,4273/6400⟩:QBox) .base .arc :=by
  exact tree_sound (t:=Tree.tip) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨1/320,1/160⟩:QBox)) (Y:=(⟨531/800,4273/6400⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc Tree.tip (⟨1/320,1/160⟩:QBox) (⟨531/800,4273/6400⟩:QBox)=true)
#print axioms RecoveredArcBatch249


end FranklRecovery.ArcData
