import RecoveredNativeFeatureRun
open Real
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1600000
namespace FranklRecovery.Features
open FranklMaxCert

/-- Compute the expensive early/late potential interval once, not
once per projection of the 25-column row. -/
def cachedRow (X H L P D B K:QBox)(j:Fin 200):Row:=
  let first := (#[boxToInt (QBox.exactQ 1),boxToInt X,boxToInt H,boxToInt P,boxToInt D,
    boxToInt (earlyBox X j),boxToInt (lateBox X H),boxToInt (knotBox X j),
    boxToInt B,boxToInt (varBox X),boxToInt K]:Array IntBox)
  let last:=Array.ofFn (fun i:Fin 14=>boxToInt (probeBoxes X H L i))
  fun i=>Fin.addCases (m:=11) (n:=14) (motive:=fun _=>IntBox)
    (fun i=>first[i.val]'(by change i.val<11;exact i.isLt)) (fun i=>last[i.val]'(by simpa only [last,Array.size_ofFn] using i.isLt)) i

theorem cachedRow_eq (X H L P D B K:QBox)(j:Fin 200):
    cachedRow X H L P D B K j=(fun i=>boxToInt (featureBoxes X H L P D B K j i)):=by
  funext i
  refine Fin.addCases (m:=11) (n:=14) (motive:=fun i=>cachedRow X H L P D B K j i=boxToInt (featureBoxes X H L P D B K j i))
    (fun i=>?_) (fun i=>?_) i
  · simp only [cachedRow,featureBoxes,Fin.addCases_left]
    fin_cases i <;> rfl
  · simp [cachedRow,featureBoxes]

def runFast (j:Fin 200)(X:QBox):Option Row:=do
  let H←Bounds.hr X
  let L←IBox.L2
  let P←IBox.phi X
  let D←IBox.dBox X
  let B←IBox.ampBox X (cellRegime j)
  let K←IBox.kb X (cellRegime j)
  pure (cachedRow X H L P D B K j)

theorem runFast_eq (j:Fin 200)(X:QBox):runFast j X=runFeature j X:=by
  unfold runFast runFeature
  simp_rw [cachedRow_eq]

#print axioms runFast_eq
end FranklRecovery.Features
