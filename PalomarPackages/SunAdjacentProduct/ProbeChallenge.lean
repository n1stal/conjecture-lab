module
public import Challenge
open Lean Elab Command
run_cmd do
  for nm in [ `SunAdjacentClaim.adjacentProductSum, `SunAdjacentClaim.minimumScore, `SunAdjacentClaim.maximumScore, `SunAdjacentClaim.sun_conjecture_4_8_i, `SunAdjacentClaim.adjacency_spectrum, `SunAdjacentClaim.sun_conjecture_4_8_ii_at_most_one] do
    let some d := (← getEnv).find? nm | throwError "missing {nm}"
    logInfo m!"{nm} LEVELS {repr d.levelParams} TYPE {repr d.type}"
    if [ `SunAdjacentClaim.adjacentProductSum, `SunAdjacentClaim.minimumScore, `SunAdjacentClaim.maximumScore].contains nm then
      if let some v := d.value? then logInfo m!"{nm} VALUE {repr v}"
