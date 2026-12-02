module
public import Challenge
open Lean Elab Command
run_cmd do
  for nm in [`WangMomentSharp.momentSquareSum, `WangMomentSharp.MomentSourceFeasible, `WangMomentSharp.momentValues, `WangMomentSharp.momentGamma,`WangMomentSharp.wang_abstract_sharp_limit] do
    let some d := (← getEnv).find? nm | throwError "missing {nm}"
    logInfo m!"{nm} LEVELS {repr d.levelParams} TYPE {repr d.type}"
    if nm != `WangMomentSharp.wang_abstract_sharp_limit then
      if let some v := d.value? then logInfo m!"{nm} VALUE {repr v}"
