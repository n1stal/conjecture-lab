module
public import Challenge
open Lean Elab Command
run_cmd do
  for nm in [`DouaiProblem.ReflexiveData,`DouaiProblem.L,`DouaiProblem.Numerator,`DouaiProblem.excess,`DouaiProblem.inDimension,`DouaiProblem.leastExcess,`DouaiProblem.K,`DouaiProblem.maxWidth,`DouaiProblem.maxNormals,`DouaiProblem.sylvesterExcess,`DouaiProblem.douai_conjecture_3_12_2] do
    let some d := (← getEnv).find? nm | throwError "missing {nm}"
    logInfo m!"{nm} LEVELS {repr d.levelParams} TYPE {repr d.type}"
    if nm != `DouaiProblem.douai_conjecture_3_12_2 then
      let some v := d.value? | throwError "missing definition value"
      logInfo m!"{nm} VALUE {repr v}"
