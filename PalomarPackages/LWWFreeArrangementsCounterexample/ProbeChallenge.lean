module
public import Challenge
open Lean Elab Command
run_cmd do
  for nm in [ `LWWFreeClaim.S,  `LWWFreeClaim.Vectors,  `LWWFreeClaim.VG,  `LWWFreeClaim.edges,  `LWWFreeClaim.Xv,  `LWWFreeClaim.delta,  `LWWFreeClaim.factor,  `LWWFreeClaim.Q,  `LWWFreeClaim.derive,  `LWWFreeClaim.logarithmic,  `LWWFreeClaim.degreeVec,  `LWWFreeClaim.freeWithDegrees,  `LWWFreeClaim.jacobianIdeal,  `LWWFreeClaim.jacobianResolution,  `LWWFreeClaim.realCoord,  `LWWFreeClaim.formsReal,  `LWWFreeClaim.represents,  `LWWFreeClaim.ChainsWithin,  `LWWFreeClaim.chainWithinFintype,  `LWWFreeClaim.realChainEvaluation,  `LWWFreeClaim.lazzaro_wakefield_weiss_problem_4_4] do
    let some d := (← getEnv).find? nm | throwError "missing {nm}"
    logInfo m!"{nm} LEVELS {repr d.levelParams} TYPE {repr d.type}"
    if nm != `LWWFreeClaim.lazzaro_wakefield_weiss_problem_4_4 then
      if let some v := d.value? then logInfo m!"{nm} VALUE {repr v}"
