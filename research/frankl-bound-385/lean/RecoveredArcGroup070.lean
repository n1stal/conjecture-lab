import RecoveredArcTree
open FranklMaxCert FranklRecovery.ArcBox FranklRecovery.Scalar
set_option maxRecDepth 100000
set_option maxHeartbeats 70000000
namespace FranklRecovery.ArcData
theorem RecoveredArcBatch289 :Region (⟨2/5,9/20⟩:QBox) (⟨253/400,139/200⟩:QBox) .linear .arc :=by
  exact tree_sound (t:=(Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip))) (n:=0) (i:=.linear) (j:=.arc) (X:=(⟨2/5,9/20⟩:QBox)) (Y:=(⟨253/400,139/200⟩:QBox)) (by decide +kernel : checkTree 0 .linear .arc (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) (⟨2/5,9/20⟩:QBox) (⟨253/400,139/200⟩:QBox)=true)
#print axioms RecoveredArcBatch289


theorem RecoveredArcBatch290 :Region (⟨9/20,1/2⟩:QBox) (⟨253/400,139/200⟩:QBox) .linear .arc :=by
  exact tree_sound (t:=(Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip))) (n:=0) (i:=.linear) (j:=.arc) (X:=(⟨9/20,1/2⟩:QBox)) (Y:=(⟨253/400,139/200⟩:QBox)) (by decide +kernel : checkTree 0 .linear .arc (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) (⟨9/20,1/2⟩:QBox) (⟨253/400,139/200⟩:QBox)=true)
#print axioms RecoveredArcBatch290


theorem RecoveredArcBatch291 :Region (⟨2/5,9/20⟩:QBox) (⟨139/200,157/200⟩:QBox) .linear .base :=by
  exact tree_sound (t:=(Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip))) (n:=0) (i:=.linear) (j:=.base) (X:=(⟨2/5,9/20⟩:QBox)) (Y:=(⟨139/200,157/200⟩:QBox)) (by decide +kernel : checkTree 0 .linear .base (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) (⟨2/5,9/20⟩:QBox) (⟨139/200,157/200⟩:QBox)=true)
#print axioms RecoveredArcBatch291


theorem RecoveredArcBatch292 :Region (⟨9/20,1/2⟩:QBox) (⟨139/200,157/200⟩:QBox) .linear .base :=by
  exact tree_sound (t:=(Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip))) (n:=0) (i:=.linear) (j:=.base) (X:=(⟨9/20,1/2⟩:QBox)) (Y:=(⟨139/200,157/200⟩:QBox)) (by decide +kernel : checkTree 0 .linear .base (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) (⟨9/20,1/2⟩:QBox) (⟨139/200,157/200⟩:QBox)=true)
#print axioms RecoveredArcBatch292


end FranklRecovery.ArcData
