module
public import Challenge
open Lean Elab Command
run_cmd do
  for nm in [ `LWWRealClaim.sign3,  `LWWRealClaim.zeros,  `LWWRealClaim.realized,  `LWWRealClaim.faces,  `LWWRealClaim.towerPair,  `LWWRealClaim.towerCount,  `LWWRealClaim.ChainsWithin,  `LWWRealClaim.chainWithinFintype,  `LWWRealClaim.Represents,  `LWWRealClaim.Core,  `LWWRealClaim.coreVec,  `LWWRealClaim.RealArrangement,  `LWWRealClaim.forms,  `LWWRealClaim.realChainEvaluation,  `LWWRealClaim.lazzaro_wakefield_weiss_problem_4_1] do
    let some d := (← getEnv).find? nm | throwError "missing {nm}"
    logInfo m!"{nm} LEVELS {repr d.levelParams} TYPE {repr d.type}"
    if nm != `LWWRealClaim.lazzaro_wakefield_weiss_problem_4_1 then
      if let some v := d.value? then logInfo m!"{nm} VALUE {repr v}"
