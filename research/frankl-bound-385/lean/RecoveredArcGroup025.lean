import RecoveredArcTree
open FranklMaxCert FranklRecovery.ArcBox FranklRecovery.Scalar
set_option maxRecDepth 100000
set_option maxHeartbeats 70000000
namespace FranklRecovery.ArcData
theorem RecoveredArcBatch094 :Region (⟨0,1/320⟩:QBox) (⟨1649/3200,207/400⟩:QBox) .base .calibrated :=by
  exact tree_sound (t:=(Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip)) (n:=0) (i:=.base) (j:=.calibrated) (X:=(⟨0,1/320⟩:QBox)) (Y:=(⟨1649/3200,207/400⟩:QBox)) (by decide +kernel : checkTree 0 .base .calibrated (Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip) (⟨0,1/320⟩:QBox) (⟨1649/3200,207/400⟩:QBox)=true)
#print axioms RecoveredArcBatch094


theorem RecoveredArcBatch095 :Region (⟨1/320,1/160⟩:QBox) (⟨821/1600,207/400⟩:QBox) .base .calibrated :=by
  exact tree_sound (t:=Tree.tip) (n:=0) (i:=.base) (j:=.calibrated) (X:=(⟨1/320,1/160⟩:QBox)) (Y:=(⟨821/1600,207/400⟩:QBox)) (by decide +kernel : checkTree 0 .base .calibrated Tree.tip (⟨1/320,1/160⟩:QBox) (⟨821/1600,207/400⟩:QBox)=true)
#print axioms RecoveredArcBatch095


theorem RecoveredArcBatch096 :Region (⟨1/160,1/80⟩:QBox) (⟨407/800,207/400⟩:QBox) .base .calibrated :=by
  exact tree_sound (t:=Tree.tip) (n:=0) (i:=.base) (j:=.calibrated) (X:=(⟨1/160,1/80⟩:QBox)) (Y:=(⟨407/800,207/400⟩:QBox)) (by decide +kernel : checkTree 0 .base .calibrated Tree.tip (⟨1/160,1/80⟩:QBox) (⟨407/800,207/400⟩:QBox)=true)
#print axioms RecoveredArcBatch096


theorem RecoveredArcBatch097 :Region (⟨1/80,1/40⟩:QBox) (⟨1/2,207/400⟩:QBox) .base .calibrated :=by
  exact tree_sound (t:=(Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip))) (n:=0) (i:=.base) (j:=.calibrated) (X:=(⟨1/80,1/40⟩:QBox)) (Y:=(⟨1/2,207/400⟩:QBox)) (by decide +kernel : checkTree 0 .base .calibrated (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) (⟨1/80,1/40⟩:QBox) (⟨1/2,207/400⟩:QBox)=true)
#print axioms RecoveredArcBatch097


theorem RecoveredArcBatch098 :Region (⟨0,1/320⟩:QBox) (⟨207/400,1663/3200⟩:QBox) .base .calibrated :=by
  exact tree_sound (t:=(Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip)) (n:=0) (i:=.base) (j:=.calibrated) (X:=(⟨0,1/320⟩:QBox)) (Y:=(⟨207/400,1663/3200⟩:QBox)) (by decide +kernel : checkTree 0 .base .calibrated (Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip) (⟨0,1/320⟩:QBox) (⟨207/400,1663/3200⟩:QBox)=true)
#print axioms RecoveredArcBatch098


end FranklRecovery.ArcData
