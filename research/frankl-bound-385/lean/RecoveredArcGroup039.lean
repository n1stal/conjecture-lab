import RecoveredArcTree
open FranklMaxCert FranklRecovery.ArcBox FranklRecovery.Scalar
set_option maxRecDepth 100000
set_option maxHeartbeats 70000000
namespace FranklRecovery.ArcData
theorem RecoveredArcBatch156 :Region (⟨0,1/320⟩:QBox) (⟨3673/6400,7371/12800⟩:QBox) .base .arc :=by
  exact tree_sound (t:=(Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip)) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨0,1/320⟩:QBox)) (Y:=(⟨3673/6400,7371/12800⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc (Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip) (⟨0,1/320⟩:QBox) (⟨3673/6400,7371/12800⟩:QBox)=true)
#print axioms RecoveredArcBatch156


theorem RecoveredArcBatch157 :Region (⟨0,1/320⟩:QBox) (⟨7371/12800,1849/3200⟩:QBox) .base .arc :=by
  exact tree_sound (t:=(Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip)) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨0,1/320⟩:QBox)) (Y:=(⟨7371/12800,1849/3200⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc (Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip) (⟨0,1/320⟩:QBox) (⟨7371/12800,1849/3200⟩:QBox)=true)
#print axioms RecoveredArcBatch157


theorem RecoveredArcBatch158 :Region (⟨1/320,1/160⟩:QBox) (⟨3673/6400,1849/3200⟩:QBox) .base .arc :=by
  exact tree_sound (t:=Tree.tip) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨1/320,1/160⟩:QBox)) (Y:=(⟨3673/6400,1849/3200⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc Tree.tip (⟨1/320,1/160⟩:QBox) (⟨3673/6400,1849/3200⟩:QBox)=true)
#print axioms RecoveredArcBatch158


theorem RecoveredArcBatch159 :Region (⟨1/160,1/80⟩:QBox) (⟨57/100,1849/3200⟩:QBox) .base .arc :=by
  exact tree_sound (t:=Tree.tip) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨1/160,1/80⟩:QBox)) (Y:=(⟨57/100,1849/3200⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc Tree.tip (⟨1/160,1/80⟩:QBox) (⟨57/100,1849/3200⟩:QBox)=true)
#print axioms RecoveredArcBatch159


end FranklRecovery.ArcData
