module
public import Challenge
open Lean Elab Command
run_cmd do
  for nm in [`LWWFieldClaim.NestedChain, `LWWFieldClaim.nestedChainFintype, `LWWFieldClaim.Represents, `LWWFieldClaim.Core, `LWWFieldClaim.coreVec, `LWWFieldClaim.ArrangementSpace, `LWWFieldClaim.hyperplaneMembership, `LWWFieldClaim.terminalRunLength, `LWWFieldClaim.terminalParityCount, `LWWFieldClaim.matroidChainEvaluation, `LWWFieldClaim.lazzaro_wakefield_weiss_problem_4_3] do
    let some d := (← getEnv).find? nm | throwError "missing {nm}"
    logInfo m!"{nm} LEVELS {repr d.levelParams} TYPE {repr d.type}"
    if nm != `LWWFieldClaim.lazzaro_wakefield_weiss_problem_4_3 then
      if let some v := d.value? then logInfo m!"{nm} VALUE {repr v}"
