import RecoveredArcTree
open FranklMaxCert FranklRecovery.ArcBox FranklRecovery.Scalar
set_option maxRecDepth 100000
set_option maxHeartbeats 70000000
namespace FranklRecovery.ArcData
theorem RecoveredArcBatch221 :Region (⟨1/320,1/160⟩:QBox) (⟨4073/6400,2049/3200⟩:QBox) .base .arc :=by
  exact tree_sound (t:=Tree.tip) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨1/320,1/160⟩:QBox)) (Y:=(⟨4073/6400,2049/3200⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc Tree.tip (⟨1/320,1/160⟩:QBox) (⟨4073/6400,2049/3200⟩:QBox)=true)
#print axioms RecoveredArcBatch221


theorem RecoveredArcBatch222 :Region (⟨1/160,1/80⟩:QBox) (⟨253/400,2049/3200⟩:QBox) .base .arc :=by
  exact tree_sound (t:=Tree.tip) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨1/160,1/80⟩:QBox)) (Y:=(⟨253/400,2049/3200⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc Tree.tip (⟨1/160,1/80⟩:QBox) (⟨253/400,2049/3200⟩:QBox)=true)
#print axioms RecoveredArcBatch222


theorem RecoveredArcBatch223 :Region (⟨0,1/320⟩:QBox) (⟨2049/3200,8221/12800⟩:QBox) .base .arc :=by
  exact tree_sound (t:=(Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip)) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨0,1/320⟩:QBox)) (Y:=(⟨2049/3200,8221/12800⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc (Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip) (⟨0,1/320⟩:QBox) (⟨2049/3200,8221/12800⟩:QBox)=true)
#print axioms RecoveredArcBatch223


theorem RecoveredArcBatch224 :Region (⟨0,1/320⟩:QBox) (⟨8221/12800,4123/6400⟩:QBox) .base .arc :=by
  exact tree_sound (t:=(Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip)) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨0,1/320⟩:QBox)) (Y:=(⟨8221/12800,4123/6400⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc (Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip) (⟨0,1/320⟩:QBox) (⟨8221/12800,4123/6400⟩:QBox)=true)
#print axioms RecoveredArcBatch224


theorem RecoveredArcBatch225 :Region (⟨1/320,1/160⟩:QBox) (⟨2049/3200,4123/6400⟩:QBox) .base .arc :=by
  exact tree_sound (t:=Tree.tip) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨1/320,1/160⟩:QBox)) (Y:=(⟨2049/3200,4123/6400⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc Tree.tip (⟨1/320,1/160⟩:QBox) (⟨2049/3200,4123/6400⟩:QBox)=true)
#print axioms RecoveredArcBatch225


end FranklRecovery.ArcData
