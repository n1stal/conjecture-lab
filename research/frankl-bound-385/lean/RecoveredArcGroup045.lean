import RecoveredArcTree
open FranklMaxCert FranklRecovery.ArcBox FranklRecovery.Scalar
set_option maxRecDepth 100000
set_option maxHeartbeats 70000000
namespace FranklRecovery.ArcData
theorem RecoveredArcBatch183 :Region (⟨1/40,1/20⟩:QBox) (⟨57/100,481/800⟩:QBox) .base .arc :=by
  exact tree_sound (t:=(Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip))) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨1/40,1/20⟩:QBox)) (Y:=(⟨57/100,481/800⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) (⟨1/40,1/20⟩:QBox) (⟨57/100,481/800⟩:QBox)=true)
#print axioms RecoveredArcBatch183


theorem RecoveredArcBatch184 :Region (⟨0,1/320⟩:QBox) (⟨481/800,7721/12800⟩:QBox) .base .arc :=by
  exact tree_sound (t:=(Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip)) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨0,1/320⟩:QBox)) (Y:=(⟨481/800,7721/12800⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc (Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip) (⟨0,1/320⟩:QBox) (⟨481/800,7721/12800⟩:QBox)=true)
#print axioms RecoveredArcBatch184


theorem RecoveredArcBatch185 :Region (⟨0,1/320⟩:QBox) (⟨7721/12800,3873/6400⟩:QBox) .base .arc :=by
  exact tree_sound (t:=(Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip)) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨0,1/320⟩:QBox)) (Y:=(⟨7721/12800,3873/6400⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc (Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip) (⟨0,1/320⟩:QBox) (⟨7721/12800,3873/6400⟩:QBox)=true)
#print axioms RecoveredArcBatch185


theorem RecoveredArcBatch186 :Region (⟨1/320,1/160⟩:QBox) (⟨481/800,3873/6400⟩:QBox) .base .arc :=by
  exact tree_sound (t:=Tree.tip) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨1/320,1/160⟩:QBox)) (Y:=(⟨481/800,3873/6400⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc Tree.tip (⟨1/320,1/160⟩:QBox) (⟨481/800,3873/6400⟩:QBox)=true)
#print axioms RecoveredArcBatch186


end FranklRecovery.ArcData
