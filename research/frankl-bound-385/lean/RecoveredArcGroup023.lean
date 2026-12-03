import RecoveredArcTree
open FranklMaxCert FranklRecovery.ArcBox FranklRecovery.Scalar
set_option maxRecDepth 100000
set_option maxHeartbeats 70000000
namespace FranklRecovery.ArcData
theorem RecoveredArcBatch085 :Region (⟨1/320,1/160⟩:QBox) (⟨1/2,807/1600⟩:QBox) .base .calibrated :=by
  exact tree_sound (t:=Tree.tip) (n:=0) (i:=.base) (j:=.calibrated) (X:=(⟨1/320,1/160⟩:QBox)) (Y:=(⟨1/2,807/1600⟩:QBox)) (by decide +kernel : checkTree 0 .base .calibrated Tree.tip (⟨1/320,1/160⟩:QBox) (⟨1/2,807/1600⟩:QBox)=true)
#print axioms RecoveredArcBatch085


theorem RecoveredArcBatch086 :Region (⟨0,1/320⟩:QBox) (⟨807/1600,1621/3200⟩:QBox) .base .calibrated :=by
  exact tree_sound (t:=(Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip)) (n:=0) (i:=.base) (j:=.calibrated) (X:=(⟨0,1/320⟩:QBox)) (Y:=(⟨807/1600,1621/3200⟩:QBox)) (by decide +kernel : checkTree 0 .base .calibrated (Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip) (⟨0,1/320⟩:QBox) (⟨807/1600,1621/3200⟩:QBox)=true)
#print axioms RecoveredArcBatch086


theorem RecoveredArcBatch087 :Region (⟨0,1/320⟩:QBox) (⟨1621/3200,407/800⟩:QBox) .base .calibrated :=by
  exact tree_sound (t:=(Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip)) (n:=0) (i:=.base) (j:=.calibrated) (X:=(⟨0,1/320⟩:QBox)) (Y:=(⟨1621/3200,407/800⟩:QBox)) (by decide +kernel : checkTree 0 .base .calibrated (Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip) (⟨0,1/320⟩:QBox) (⟨1621/3200,407/800⟩:QBox)=true)
#print axioms RecoveredArcBatch087


theorem RecoveredArcBatch088 :Region (⟨1/320,1/160⟩:QBox) (⟨807/1600,407/800⟩:QBox) .base .calibrated :=by
  exact tree_sound (t:=Tree.tip) (n:=0) (i:=.base) (j:=.calibrated) (X:=(⟨1/320,1/160⟩:QBox)) (Y:=(⟨807/1600,407/800⟩:QBox)) (by decide +kernel : checkTree 0 .base .calibrated Tree.tip (⟨1/320,1/160⟩:QBox) (⟨807/1600,407/800⟩:QBox)=true)
#print axioms RecoveredArcBatch088


theorem RecoveredArcBatch089 :Region (⟨1/160,1/80⟩:QBox) (⟨1/2,407/800⟩:QBox) .base .calibrated :=by
  exact tree_sound (t:=Tree.tip) (n:=0) (i:=.base) (j:=.calibrated) (X:=(⟨1/160,1/80⟩:QBox)) (Y:=(⟨1/2,407/800⟩:QBox)) (by decide +kernel : checkTree 0 .base .calibrated Tree.tip (⟨1/160,1/80⟩:QBox) (⟨1/2,407/800⟩:QBox)=true)
#print axioms RecoveredArcBatch089


end FranklRecovery.ArcData
