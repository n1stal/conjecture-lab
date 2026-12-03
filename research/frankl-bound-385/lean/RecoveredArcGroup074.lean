import RecoveredArcTree
open FranklMaxCert FranklRecovery.ArcBox FranklRecovery.Scalar
set_option maxRecDepth 100000
set_option maxHeartbeats 70000000
namespace FranklRecovery.ArcData
theorem RecoveredArcBatch307 :Region (⟨57/100,139/200⟩:QBox) (⟨7/8,1⟩:QBox) .arc .base :=by
  exact tree_sound (t:=(Tree.l Tree.tip (Tree.r Tree.tip Tree.tip))) (n:=0) (i:=.arc) (j:=.base) (X:=(⟨57/100,139/200⟩:QBox)) (Y:=(⟨7/8,1⟩:QBox)) (by decide +kernel : checkTree 0 .arc .base (Tree.l Tree.tip (Tree.r Tree.tip Tree.tip)) (⟨57/100,139/200⟩:QBox) (⟨7/8,1⟩:QBox)=true)
#print axioms RecoveredArcBatch307


end FranklRecovery.ArcData
