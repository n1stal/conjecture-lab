module
public import Challenge
open Lean Elab Command
run_cmd do
  for nm in [`LER.incomp,`LER.decidableIncomp,`LER.extensions,`LER.extensionCount,`LER.chan_pak_sharp,`LER.chan_pak_unrestricted_false] do
    let some d := (← getEnv).find? nm | throwError "missing {nm}"
    logInfo m!"{nm} LEVELS {repr d.levelParams} TYPE {repr d.type}"
    if nm != `LER.chan_pak_sharp && nm != `LER.chan_pak_unrestricted_false then
      let some v := d.value? | throwError "missing body"
      logInfo m!"{nm} VALUE {repr v}"
