import RecoveredArcTree
open FranklMaxCert FranklRecovery.ArcBox FranklRecovery.Scalar
set_option maxRecDepth 100000
set_option maxHeartbeats 70000000
namespace FranklRecovery.ArcData
theorem RecoveredArcBatch298 :Region (⟨1/2,57/100⟩:QBox) (⟨139/200,37/50⟩:QBox) .calibrated .base :=by
  exact tree_sound (t:=(Tree.l (Tree.r Tree.tip Tree.tip) (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)))) (n:=0) (i:=.calibrated) (j:=.base) (X:=(⟨1/2,57/100⟩:QBox)) (Y:=(⟨139/200,37/50⟩:QBox)) (by decide +kernel : checkTree 0 .calibrated .base (Tree.l (Tree.r Tree.tip Tree.tip) (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip))) (⟨1/2,57/100⟩:QBox) (⟨139/200,37/50⟩:QBox)=true)
#print axioms RecoveredArcBatch298


theorem RecoveredArcBatch299 :Region (⟨1/2,57/100⟩:QBox) (⟨37/50,157/200⟩:QBox) .calibrated .base :=by
  exact tree_sound (t:=(Tree.l Tree.tip Tree.tip)) (n:=0) (i:=.calibrated) (j:=.base) (X:=(⟨1/2,57/100⟩:QBox)) (Y:=(⟨37/50,157/200⟩:QBox)) (by decide +kernel : checkTree 0 .calibrated .base (Tree.l Tree.tip Tree.tip) (⟨1/2,57/100⟩:QBox) (⟨37/50,157/200⟩:QBox)=true)
#print axioms RecoveredArcBatch299


theorem RecoveredArcBatch300 :Region (⟨1/2,57/100⟩:QBox) (⟨157/200,7/8⟩:QBox) .calibrated .base :=by
  exact tree_sound (t:=Tree.tip) (n:=0) (i:=.calibrated) (j:=.base) (X:=(⟨1/2,57/100⟩:QBox)) (Y:=(⟨157/200,7/8⟩:QBox)) (by decide +kernel : checkTree 0 .calibrated .base Tree.tip (⟨1/2,57/100⟩:QBox) (⟨157/200,7/8⟩:QBox)=true)
#print axioms RecoveredArcBatch300


theorem RecoveredArcBatch301 :Region (⟨1/2,57/100⟩:QBox) (⟨7/8,1⟩:QBox) .calibrated .base :=by
  exact tree_sound (t:=Tree.tip) (n:=0) (i:=.calibrated) (j:=.base) (X:=(⟨1/2,57/100⟩:QBox)) (Y:=(⟨7/8,1⟩:QBox)) (by decide +kernel : checkTree 0 .calibrated .base Tree.tip (⟨1/2,57/100⟩:QBox) (⟨7/8,1⟩:QBox)=true)
#print axioms RecoveredArcBatch301


theorem RecoveredArcBatch302 :Region (⟨57/100,253/400⟩:QBox) (⟨57/100,139/200⟩:QBox) .arc .arc :=by
  exact tree_sound (t:=(Tree.r Tree.tip (Tree.l (Tree.r Tree.tip Tree.tip) Tree.tip))) (n:=0) (i:=.arc) (j:=.arc) (X:=(⟨57/100,253/400⟩:QBox)) (Y:=(⟨57/100,139/200⟩:QBox)) (by decide +kernel : checkTree 0 .arc .arc (Tree.r Tree.tip (Tree.l (Tree.r Tree.tip Tree.tip) Tree.tip)) (⟨57/100,253/400⟩:QBox) (⟨57/100,139/200⟩:QBox)=true)
#print axioms RecoveredArcBatch302


end FranklRecovery.ArcData
