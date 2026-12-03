import RecoveredArcTree
open FranklMaxCert FranklRecovery.ArcBox FranklRecovery.Scalar
set_option maxRecDepth 100000
set_option maxHeartbeats 70000000
namespace FranklRecovery.ArcData
theorem RecoveredArcBatch286 :Region (⟨9/20,1/2⟩:QBox) (⟨2/5,1/2⟩:QBox) .linear .linear :=by
  exact tree_sound (t:=(Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip))) (n:=0) (i:=.linear) (j:=.linear) (X:=(⟨9/20,1/2⟩:QBox)) (Y:=(⟨2/5,1/2⟩:QBox)) (by decide +kernel : checkTree 0 .linear .linear (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) (⟨9/20,1/2⟩:QBox) (⟨2/5,1/2⟩:QBox)=true)
#print axioms RecoveredArcBatch286


theorem RecoveredArcBatch287 :Region (⟨2/5,1/2⟩:QBox) (⟨1/2,57/100⟩:QBox) .linear .calibrated :=by
  exact tree_sound (t:=(Tree.l (Tree.r Tree.tip Tree.tip) (Tree.r Tree.tip Tree.tip))) (n:=0) (i:=.linear) (j:=.calibrated) (X:=(⟨2/5,1/2⟩:QBox)) (Y:=(⟨1/2,57/100⟩:QBox)) (by decide +kernel : checkTree 0 .linear .calibrated (Tree.l (Tree.r Tree.tip Tree.tip) (Tree.r Tree.tip Tree.tip)) (⟨2/5,1/2⟩:QBox) (⟨1/2,57/100⟩:QBox)=true)
#print axioms RecoveredArcBatch287


theorem RecoveredArcBatch288 :Region (⟨2/5,1/2⟩:QBox) (⟨57/100,253/400⟩:QBox) .linear .arc :=by
  exact tree_sound (t:=(Tree.l (Tree.r Tree.tip (Tree.l Tree.tip Tree.tip)) (Tree.r Tree.tip (Tree.l Tree.tip Tree.tip)))) (n:=0) (i:=.linear) (j:=.arc) (X:=(⟨2/5,1/2⟩:QBox)) (Y:=(⟨57/100,253/400⟩:QBox)) (by decide +kernel : checkTree 0 .linear .arc (Tree.l (Tree.r Tree.tip (Tree.l Tree.tip Tree.tip)) (Tree.r Tree.tip (Tree.l Tree.tip Tree.tip))) (⟨2/5,1/2⟩:QBox) (⟨57/100,253/400⟩:QBox)=true)
#print axioms RecoveredArcBatch288


end FranklRecovery.ArcData
