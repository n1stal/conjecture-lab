module
public import Challenge
open Lean Elab Command
run_cmd do
  for nm in [`DouaiProblem.ReflexiveData,`DouaiProblem.L,`DouaiProblem.Numerator,`DouaiProblem.excess,`DouaiProblem.values,`DouaiProblem.K,`DouaiProblem.c,`DouaiProblem.sharp_douai_variance] do
    let some d := (← getEnv).find? nm | throwError "missing {nm}"
    logInfo m!"{nm} LEVELS {repr d.levelParams} TYPE {repr d.type}"
    if nm != `DouaiProblem.sharp_douai_variance then
      let some v := d.value? | throwError "missing definition value"
      logInfo m!"{nm} VALUE {repr v}"
