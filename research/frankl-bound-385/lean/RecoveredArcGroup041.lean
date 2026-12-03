import RecoveredArcTree
open FranklMaxCert FranklRecovery.ArcBox FranklRecovery.Scalar
set_option maxRecDepth 100000
set_option maxHeartbeats 70000000
namespace FranklRecovery.ArcData
theorem RecoveredArcBatch164 :Region (⟨0,1/320⟩:QBox) (⟨7471/12800,937/1600⟩:QBox) .base .arc :=by
  exact tree_sound (t:=(Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip)) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨0,1/320⟩:QBox)) (Y:=(⟨7471/12800,937/1600⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc (Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip) (⟨0,1/320⟩:QBox) (⟨7471/12800,937/1600⟩:QBox)=true)
#print axioms RecoveredArcBatch164


theorem RecoveredArcBatch165 :Region (⟨1/320,1/160⟩:QBox) (⟨3723/6400,937/1600⟩:QBox) .base .arc :=by
  exact tree_sound (t:=Tree.tip) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨1/320,1/160⟩:QBox)) (Y:=(⟨3723/6400,937/1600⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc Tree.tip (⟨1/320,1/160⟩:QBox) (⟨3723/6400,937/1600⟩:QBox)=true)
#print axioms RecoveredArcBatch165


theorem RecoveredArcBatch166 :Region (⟨1/160,1/80⟩:QBox) (⟨1849/3200,937/1600⟩:QBox) .base .arc :=by
  exact tree_sound (t:=Tree.tip) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨1/160,1/80⟩:QBox)) (Y:=(⟨1849/3200,937/1600⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc Tree.tip (⟨1/160,1/80⟩:QBox) (⟨1849/3200,937/1600⟩:QBox)=true)
#print axioms RecoveredArcBatch166


theorem RecoveredArcBatch167 :Region (⟨1/80,1/40⟩:QBox) (⟨57/100,937/1600⟩:QBox) .base .arc :=by
  exact tree_sound (t:=(Tree.r (Tree.l Tree.tip Tree.tip) Tree.tip)) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨1/80,1/40⟩:QBox)) (Y:=(⟨57/100,937/1600⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc (Tree.r (Tree.l Tree.tip Tree.tip) Tree.tip) (⟨1/80,1/40⟩:QBox) (⟨57/100,937/1600⟩:QBox)=true)
#print axioms RecoveredArcBatch167


theorem RecoveredArcBatch168 :Region (⟨0,1/320⟩:QBox) (⟨937/1600,7521/12800⟩:QBox) .base .arc :=by
  exact tree_sound (t:=(Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip)) (n:=0) (i:=.base) (j:=.arc) (X:=(⟨0,1/320⟩:QBox)) (Y:=(⟨937/1600,7521/12800⟩:QBox)) (by decide +kernel : checkTree 0 .base .arc (Tree.l (Tree.r (Tree.l Tree.tip Tree.tip) (Tree.l Tree.tip Tree.tip)) Tree.tip) (⟨0,1/320⟩:QBox) (⟨937/1600,7521/12800⟩:QBox)=true)
#print axioms RecoveredArcBatch168


end FranklRecovery.ArcData
