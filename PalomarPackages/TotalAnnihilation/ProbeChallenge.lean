module
public import Challenge
open Lean Elab Command
run_cmd do
  for nm in [`TotalAnnihilation.simpleTD, `TotalAnnihilation.simpleAnn, `TotalAnnihilation.desormeaux_haynes_henning_conjecture, `TotalAnnihilation.graffiti299_simple, `TotalAnnihilation.fourNext, `TotalAnnihilation.simpleHasFourCycle, `TotalAnnihilation.simpleC4FreeCharacteristic, `TotalAnnihilation.graffiti298_simple] do
    let some d := (← getEnv).find? nm | throwError "missing {nm}"
    logInfo m!"{nm} LEVELS {repr d.levelParams} TYPE {repr d.type}"
    if nm == `TotalAnnihilation.simpleTD || nm == `TotalAnnihilation.simpleAnn || nm == `TotalAnnihilation.fourNext || nm == `TotalAnnihilation.simpleHasFourCycle || nm == `TotalAnnihilation.simpleC4FreeCharacteristic then
      if let some v := d.value? then logInfo m!"{nm} VALUE {repr v}"
