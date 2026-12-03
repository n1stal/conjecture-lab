import RecoveredArcTree
open FranklMaxCert FranklRecovery.ArcBox FranklRecovery.Scalar
set_option maxRecDepth 100000
set_option maxHeartbeats 70000000
namespace FranklRecovery.ArcData
theorem RecoveredArcBatch204 :Region (⟨1/320,1/160⟩:QBox) (⟨3973/6400,1999/3200⟩:QBox) .base .arc :=by
  exact tree_sound (t:=Tree.tip) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨1/320,1/160⟩:QBox)) (Y:=(⟨3973/6400,1999/3200⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc Tree.tip (⟨1/320,1/160⟩:QBox) (⟨3973/6400,1999/3200⟩:QBox)=true)
#print axioms RecoveredArcBatch204


theorem RecoveredArcBatch205 :Region (⟨1/160,1/80⟩:QBox) (⟨987/1600,1999/3200⟩:QBox) .base .arc :=by
  exact tree_sound (t:=Tree.tip) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨1/160,1/80⟩:QBox)) (Y:=(⟨987/1600,1999/3200⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc Tree.tip (⟨1/160,1/80⟩:QBox) (⟨987/1600,1999/3200⟩:QBox)=true)
#print axioms RecoveredArcBatch205


theorem RecoveredArcBatch206 :Region (⟨0,1/320⟩:QBox) (⟨1999/3200,8021/12800⟩:QBox) .base .arc :=by
  exact tree_sound (t:=(Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip)) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨0,1/320⟩:QBox)) (Y:=(⟨1999/3200,8021/12800⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc (Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip) (⟨0,1/320⟩:QBox) (⟨1999/3200,8021/12800⟩:QBox)=true)
#print axioms RecoveredArcBatch206


theorem RecoveredArcBatch207 :Region (⟨0,1/320⟩:QBox) (⟨8021/12800,4023/6400⟩:QBox) .base .arc :=by
  exact tree_sound (t:=(Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip)) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨0,1/320⟩:QBox)) (Y:=(⟨8021/12800,4023/6400⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc (Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip) (⟨0,1/320⟩:QBox) (⟨8021/12800,4023/6400⟩:QBox)=true)
#print axioms RecoveredArcBatch207


theorem RecoveredArcBatch208 :Region (⟨1/320,1/160⟩:QBox) (⟨1999/3200,4023/6400⟩:QBox) .base .arc :=by
  exact tree_sound (t:=Tree.tip) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨1/320,1/160⟩:QBox)) (Y:=(⟨1999/3200,4023/6400⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc Tree.tip (⟨1/320,1/160⟩:QBox) (⟨1999/3200,4023/6400⟩:QBox)=true)
#print axioms RecoveredArcBatch208


end FranklRecovery.ArcData
