import RecoveredArcTree
open FranklMaxCert FranklRecovery.ArcBox FranklRecovery.Scalar
set_option maxRecDepth 100000
set_option maxHeartbeats 70000000
namespace FranklRecovery.ArcData
theorem RecoveredArcBatch214 :Region (⟨1/40,1/20⟩:QBox) (⟨481/800,253/400⟩:QBox) .base .arc :=by
  exact tree_sound (t:=(Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip))) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨1/40,1/20⟩:QBox)) (Y:=(⟨481/800,253/400⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) (⟨1/40,1/20⟩:QBox) (⟨481/800,253/400⟩:QBox)=true)
#print axioms RecoveredArcBatch214


theorem RecoveredArcBatch215 :Region (⟨1/20,1/10⟩:QBox) (⟨57/100,253/400⟩:QBox) .base .arc :=by
  exact tree_sound (t:=(Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip))) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨1/20,1/10⟩:QBox)) (Y:=(⟨57/100,253/400⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) (⟨1/20,1/10⟩:QBox) (⟨57/100,253/400⟩:QBox)=true)
#print axioms RecoveredArcBatch215


theorem RecoveredArcBatch216 :Region (⟨0,1/320⟩:QBox) (⟨253/400,8121/12800⟩:QBox) .base .arc :=by
  exact tree_sound (t:=(Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip)) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨0,1/320⟩:QBox)) (Y:=(⟨253/400,8121/12800⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc (Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip) (⟨0,1/320⟩:QBox) (⟨253/400,8121/12800⟩:QBox)=true)
#print axioms RecoveredArcBatch216


end FranklRecovery.ArcData
