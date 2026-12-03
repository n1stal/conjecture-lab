import RecoveredArcTree
open FranklMaxCert FranklRecovery.ArcBox FranklRecovery.Scalar
set_option maxRecDepth 100000
set_option maxHeartbeats 70000000
namespace FranklRecovery.ArcData
theorem RecoveredArcBatch226 :Region (⟨0,1/320⟩:QBox) (⟨4123/6400,8271/12800⟩:QBox) .base .arc :=by
  exact tree_sound (t:=(Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip)) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨0,1/320⟩:QBox)) (Y:=(⟨4123/6400,8271/12800⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc (Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip) (⟨0,1/320⟩:QBox) (⟨4123/6400,8271/12800⟩:QBox)=true)
#print axioms RecoveredArcBatch226


theorem RecoveredArcBatch227 :Region (⟨0,1/320⟩:QBox) (⟨8271/12800,1037/1600⟩:QBox) .base .arc :=by
  exact tree_sound (t:=(Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip)) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨0,1/320⟩:QBox)) (Y:=(⟨8271/12800,1037/1600⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc (Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip) (⟨0,1/320⟩:QBox) (⟨8271/12800,1037/1600⟩:QBox)=true)
#print axioms RecoveredArcBatch227


theorem RecoveredArcBatch228 :Region (⟨1/320,1/160⟩:QBox) (⟨4123/6400,1037/1600⟩:QBox) .base .arc :=by
  exact tree_sound (t:=Tree.tip) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨1/320,1/160⟩:QBox)) (Y:=(⟨4123/6400,1037/1600⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc Tree.tip (⟨1/320,1/160⟩:QBox) (⟨4123/6400,1037/1600⟩:QBox)=true)
#print axioms RecoveredArcBatch228


theorem RecoveredArcBatch229 :Region (⟨1/160,1/80⟩:QBox) (⟨2049/3200,1037/1600⟩:QBox) .base .arc :=by
  exact tree_sound (t:=Tree.tip) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨1/160,1/80⟩:QBox)) (Y:=(⟨2049/3200,1037/1600⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc Tree.tip (⟨1/160,1/80⟩:QBox) (⟨2049/3200,1037/1600⟩:QBox)=true)
#print axioms RecoveredArcBatch229


theorem RecoveredArcBatch230 :Region (⟨1/80,1/40⟩:QBox) (⟨253/400,1037/1600⟩:QBox) .base .arc :=by
  exact tree_sound (t:=Tree.tip) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨1/80,1/40⟩:QBox)) (Y:=(⟨253/400,1037/1600⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc Tree.tip (⟨1/80,1/40⟩:QBox) (⟨253/400,1037/1600⟩:QBox)=true)
#print axioms RecoveredArcBatch230


end FranklRecovery.ArcData
