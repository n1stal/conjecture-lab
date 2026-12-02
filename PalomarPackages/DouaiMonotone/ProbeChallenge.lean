module
public import Challenge
open Lean Elab Command
run_cmd do
  for nm in [`DouaiProblem.ReflexiveData,`DouaiProblem.L,`DouaiProblem.Numerator,`DouaiProblem.excess,`DouaiProblem.inDimension,`DouaiProblem.leastExcess,`DouaiProblem.douai_conjecture_3_12_1] do
    let some d := (← getEnv).find? nm | throwError "missing {nm}"
    logInfo m!"{nm} LEVELS {repr d.levelParams} TYPE {repr d.type}"
    if nm != `DouaiProblem.douai_conjecture_3_12_1 then
      let some v := d.value? | throwError "missing definition value"
      logInfo m!"{nm} VALUE {repr v}"
