import RecoveredArcTree
open FranklMaxCert FranklRecovery.ArcBox FranklRecovery.Scalar
set_option maxRecDepth 100000
set_option maxHeartbeats 70000000
namespace FranklRecovery.ArcData
theorem RecoveredArcBatch130 :Region (⟨0,1/320⟩:QBox) (⟨71/128,891/1600⟩:QBox) .base .calibrated :=by
  exact tree_sound (t:=(Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip)) (n:=0) (i:=.base) (j:=.calibrated) (X:=(⟨0,1/320⟩:QBox)) (Y:=(⟨71/128,891/1600⟩:QBox)) (by decide +kernel : checkTree 0 .base .calibrated (Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip) (⟨0,1/320⟩:QBox) (⟨71/128,891/1600⟩:QBox)=true)
#print axioms RecoveredArcBatch130


theorem RecoveredArcBatch131 :Region (⟨1/320,1/160⟩:QBox) (⟨221/400,891/1600⟩:QBox) .base .calibrated :=by
  exact tree_sound (t:=Tree.tip) (n:=0) (i:=.base) (j:=.calibrated) (X:=(⟨1/320,1/160⟩:QBox)) (Y:=(⟨221/400,891/1600⟩:QBox)) (by decide +kernel : checkTree 0 .base .calibrated Tree.tip (⟨1/320,1/160⟩:QBox) (⟨221/400,891/1600⟩:QBox)=true)
#print axioms RecoveredArcBatch131


theorem RecoveredArcBatch132 :Region (⟨0,1/320⟩:QBox) (⟨891/1600,1789/3200⟩:QBox) .base .calibrated :=by
  exact tree_sound (t:=(Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip)) (n:=0) (i:=.base) (j:=.calibrated) (X:=(⟨0,1/320⟩:QBox)) (Y:=(⟨891/1600,1789/3200⟩:QBox)) (by decide +kernel : checkTree 0 .base .calibrated (Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip) (⟨0,1/320⟩:QBox) (⟨891/1600,1789/3200⟩:QBox)=true)
#print axioms RecoveredArcBatch132


theorem RecoveredArcBatch133 :Region (⟨0,1/320⟩:QBox) (⟨1789/3200,449/800⟩:QBox) .base .calibrated :=by
  exact tree_sound (t:=(Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip)) (n:=0) (i:=.base) (j:=.calibrated) (X:=(⟨0,1/320⟩:QBox)) (Y:=(⟨1789/3200,449/800⟩:QBox)) (by decide +kernel : checkTree 0 .base .calibrated (Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip) (⟨0,1/320⟩:QBox) (⟨1789/3200,449/800⟩:QBox)=true)
#print axioms RecoveredArcBatch133


end FranklRecovery.ArcData
