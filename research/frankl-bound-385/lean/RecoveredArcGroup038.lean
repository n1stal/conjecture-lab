import RecoveredArcTree
open FranklMaxCert FranklRecovery.ArcBox FranklRecovery.Scalar
set_option maxRecDepth 100000
set_option maxHeartbeats 70000000
namespace FranklRecovery.ArcData
theorem RecoveredArcBatch152 :Region (⟨7/20,2/5⟩:QBox) (⟨1/2,57/100⟩:QBox) .base .calibrated :=by
  exact tree_sound (t:=(Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip))) (n:=0) (i:=.base) (j:=.calibrated) (X:=(⟨7/20,2/5⟩:QBox)) (Y:=(⟨1/2,57/100⟩:QBox)) (by decide +kernel : checkTree 0 .base .calibrated (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) (⟨7/20,2/5⟩:QBox) (⟨1/2,57/100⟩:QBox)=true)
#print axioms RecoveredArcBatch152


theorem RecoveredArcBatch153 :Region (⟨0,1/320⟩:QBox) (⟨57/100,7321/12800⟩:QBox) .base .arc :=by
  exact tree_sound (t:=(Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip)) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨0,1/320⟩:QBox)) (Y:=(⟨57/100,7321/12800⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc (Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip) (⟨0,1/320⟩:QBox) (⟨57/100,7321/12800⟩:QBox)=true)
#print axioms RecoveredArcBatch153


theorem RecoveredArcBatch154 :Region (⟨0,1/320⟩:QBox) (⟨7321/12800,3673/6400⟩:QBox) .base .arc :=by
  exact tree_sound (t:=(Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip)) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨0,1/320⟩:QBox)) (Y:=(⟨7321/12800,3673/6400⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc (Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip) (⟨0,1/320⟩:QBox) (⟨7321/12800,3673/6400⟩:QBox)=true)
#print axioms RecoveredArcBatch154


theorem RecoveredArcBatch155 :Region (⟨1/320,1/160⟩:QBox) (⟨57/100,3673/6400⟩:QBox) .base .arc :=by
  exact tree_sound (t:=Tree.tip) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨1/320,1/160⟩:QBox)) (Y:=(⟨57/100,3673/6400⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc Tree.tip (⟨1/320,1/160⟩:QBox) (⟨57/100,3673/6400⟩:QBox)=true)
#print axioms RecoveredArcBatch155


end FranklRecovery.ArcData
