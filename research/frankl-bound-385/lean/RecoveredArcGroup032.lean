import RecoveredArcTree
open FranklMaxCert FranklRecovery.ArcBox FranklRecovery.Scalar
set_option maxRecDepth 100000
set_option maxHeartbeats 70000000
namespace FranklRecovery.ArcData
theorem RecoveredArcBatch125 :Region (⟨0,1/320⟩:QBox) (⟨1761/3200,221/400⟩:QBox) .base .calibrated :=by
  exact tree_sound (t:=(Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip)) (n:=0) (i:=.base) (j:=.calibrated) (X:=(⟨0,1/320⟩:QBox)) (Y:=(⟨1761/3200,221/400⟩:QBox)) (by decide +kernel : checkTree 0 .base .calibrated (Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip) (⟨0,1/320⟩:QBox) (⟨1761/3200,221/400⟩:QBox)=true)
#print axioms RecoveredArcBatch125


theorem RecoveredArcBatch126 :Region (⟨1/320,1/160⟩:QBox) (⟨877/1600,221/400⟩:QBox) .base .calibrated :=by
  exact tree_sound (t:=Tree.tip) (n:=0) (i:=.base) (j:=.calibrated) (X:=(⟨1/320,1/160⟩:QBox)) (Y:=(⟨877/1600,221/400⟩:QBox)) (by decide +kernel : checkTree 0 .base .calibrated Tree.tip (⟨1/320,1/160⟩:QBox) (⟨877/1600,221/400⟩:QBox)=true)
#print axioms RecoveredArcBatch126


theorem RecoveredArcBatch127 :Region (⟨1/160,1/80⟩:QBox) (⟨87/160,221/400⟩:QBox) .base .calibrated :=by
  exact tree_sound (t:=Tree.tip) (n:=0) (i:=.base) (j:=.calibrated) (X:=(⟨1/160,1/80⟩:QBox)) (Y:=(⟨87/160,221/400⟩:QBox)) (by decide +kernel : checkTree 0 .base .calibrated Tree.tip (⟨1/160,1/80⟩:QBox) (⟨87/160,221/400⟩:QBox)=true)
#print axioms RecoveredArcBatch127


theorem RecoveredArcBatch128 :Region (⟨1/80,1/40⟩:QBox) (⟨107/200,221/400⟩:QBox) .base .calibrated :=by
  exact tree_sound (t:=(Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip))) (n:=0) (i:=.base) (j:=.calibrated) (X:=(⟨1/80,1/40⟩:QBox)) (Y:=(⟨107/200,221/400⟩:QBox)) (by decide +kernel : checkTree 0 .base .calibrated (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) (⟨1/80,1/40⟩:QBox) (⟨107/200,221/400⟩:QBox)=true)
#print axioms RecoveredArcBatch128


theorem RecoveredArcBatch129 :Region (⟨0,1/320⟩:QBox) (⟨221/400,71/128⟩:QBox) .base .calibrated :=by
  exact tree_sound (t:=(Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip)) (n:=0) (i:=.base) (j:=.calibrated) (X:=(⟨0,1/320⟩:QBox)) (Y:=(⟨221/400,71/128⟩:QBox)) (by decide +kernel : checkTree 0 .base .calibrated (Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip) (⟨0,1/320⟩:QBox) (⟨221/400,71/128⟩:QBox)=true)
#print axioms RecoveredArcBatch129


end FranklRecovery.ArcData
