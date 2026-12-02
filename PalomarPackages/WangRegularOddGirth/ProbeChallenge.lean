module
public import Challenge
open Lean Elab Command
run_cmd do
  for nm in [`WangRegular.oddGirthAtLeast, `WangRegular.adjHermitian, `WangRegular.graphMin, `WangRegular.regularRatio, `WangRegular.regularValues, `WangRegular.regularGamma, `WangRegular.wang_regular_sharp_limit] do
    let some d := (← getEnv).find? nm | throwError "missing {nm}"
    logInfo m!"{nm} LEVELS {repr d.levelParams} TYPE {repr d.type}"
    if nm != `WangRegular.wang_regular_sharp_limit && nm != `WangRegular.adjHermitian then
      if let some v := d.value? then logInfo m!"{nm} VALUE {repr v}"
