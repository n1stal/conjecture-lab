import RecoveredArcTree
open FranklMaxCert FranklRecovery.ArcBox FranklRecovery.Scalar
set_option maxRecDepth 100000
set_option maxHeartbeats 70000000
namespace FranklRecovery.ArcData
theorem RecoveredArcBatch195 :Region (⟨0,1/320⟩:QBox) (⟨7871/12800,987/1600⟩:QBox) .base .arc :=by
  exact tree_sound (t:=(Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip)) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨0,1/320⟩:QBox)) (Y:=(⟨7871/12800,987/1600⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc (Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip) (⟨0,1/320⟩:QBox) (⟨7871/12800,987/1600⟩:QBox)=true)
#print axioms RecoveredArcBatch195


theorem RecoveredArcBatch196 :Region (⟨1/320,1/160⟩:QBox) (⟨3923/6400,987/1600⟩:QBox) .base .arc :=by
  exact tree_sound (t:=Tree.tip) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨1/320,1/160⟩:QBox)) (Y:=(⟨3923/6400,987/1600⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc Tree.tip (⟨1/320,1/160⟩:QBox) (⟨3923/6400,987/1600⟩:QBox)=true)
#print axioms RecoveredArcBatch196


theorem RecoveredArcBatch197 :Region (⟨1/160,1/80⟩:QBox) (⟨1949/3200,987/1600⟩:QBox) .base .arc :=by
  exact tree_sound (t:=Tree.tip) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨1/160,1/80⟩:QBox)) (Y:=(⟨1949/3200,987/1600⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc Tree.tip (⟨1/160,1/80⟩:QBox) (⟨1949/3200,987/1600⟩:QBox)=true)
#print axioms RecoveredArcBatch197


theorem RecoveredArcBatch198 :Region (⟨1/80,1/40⟩:QBox) (⟨481/800,987/1600⟩:QBox) .base .arc :=by
  exact tree_sound (t:=Tree.tip) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨1/80,1/40⟩:QBox)) (Y:=(⟨481/800,987/1600⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc Tree.tip (⟨1/80,1/40⟩:QBox) (⟨481/800,987/1600⟩:QBox)=true)
#print axioms RecoveredArcBatch198


theorem RecoveredArcBatch199 :Region (⟨0,1/320⟩:QBox) (⟨987/1600,7921/12800⟩:QBox) .base .arc :=by
  exact tree_sound (t:=(Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip)) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨0,1/320⟩:QBox)) (Y:=(⟨987/1600,7921/12800⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc (Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip) (⟨0,1/320⟩:QBox) (⟨987/1600,7921/12800⟩:QBox)=true)
#print axioms RecoveredArcBatch199


end FranklRecovery.ArcData
