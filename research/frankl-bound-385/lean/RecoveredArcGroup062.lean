import RecoveredArcTree
open FranklMaxCert FranklRecovery.ArcBox FranklRecovery.Scalar
set_option maxRecDepth 100000
set_option maxHeartbeats 70000000
namespace FranklRecovery.ArcData
theorem RecoveredArcBatch258 :Region (⟨0,1/320⟩:QBox) (⟨8671/12800,1087/1600⟩:QBox) .base .arc :=by
  exact tree_sound (t:=(Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip)) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨0,1/320⟩:QBox)) (Y:=(⟨8671/12800,1087/1600⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc (Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip) (⟨0,1/320⟩:QBox) (⟨8671/12800,1087/1600⟩:QBox)=true)
#print axioms RecoveredArcBatch258


theorem RecoveredArcBatch259 :Region (⟨1/320,1/160⟩:QBox) (⟨4323/6400,1087/1600⟩:QBox) .base .arc :=by
  exact tree_sound (t:=Tree.tip) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨1/320,1/160⟩:QBox)) (Y:=(⟨4323/6400,1087/1600⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc Tree.tip (⟨1/320,1/160⟩:QBox) (⟨4323/6400,1087/1600⟩:QBox)=true)
#print axioms RecoveredArcBatch259


theorem RecoveredArcBatch260 :Region (⟨1/160,1/80⟩:QBox) (⟨2149/3200,1087/1600⟩:QBox) .base .arc :=by
  exact tree_sound (t:=Tree.tip) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨1/160,1/80⟩:QBox)) (Y:=(⟨2149/3200,1087/1600⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc Tree.tip (⟨1/160,1/80⟩:QBox) (⟨2149/3200,1087/1600⟩:QBox)=true)
#print axioms RecoveredArcBatch260


theorem RecoveredArcBatch261 :Region (⟨1/80,1/40⟩:QBox) (⟨531/800,1087/1600⟩:QBox) .base .arc :=by
  exact tree_sound (t:=Tree.tip) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨1/80,1/40⟩:QBox)) (Y:=(⟨531/800,1087/1600⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc Tree.tip (⟨1/80,1/40⟩:QBox) (⟨531/800,1087/1600⟩:QBox)=true)
#print axioms RecoveredArcBatch261


theorem RecoveredArcBatch262 :Region (⟨0,1/320⟩:QBox) (⟨1087/1600,8721/12800⟩:QBox) .base .arc :=by
  exact tree_sound (t:=(Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip)) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨0,1/320⟩:QBox)) (Y:=(⟨1087/1600,8721/12800⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc (Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip) (⟨0,1/320⟩:QBox) (⟨1087/1600,8721/12800⟩:QBox)=true)
#print axioms RecoveredArcBatch262


end FranklRecovery.ArcData
