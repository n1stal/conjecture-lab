module
public import Challenge
open Lean Elab Command
run_cmd do
  for nm in [`SuperStandardIncidence.SourceStandard, `SuperStandardIncidence.SourceSuperStandard, `SuperStandardIncidence.mu, `SuperStandardIncidence.SourceRows, `SuperStandardIncidence.SourceCols, `SuperStandardIncidence.sourceMatrix, `SuperStandardIncidence.IndexOne, `SuperStandardIncidence.ducey_conjecture_E3, `SuperStandardIncidence.source_square_inverse, `SuperStandardIncidence.source_rows_excess, `SuperStandardIncidence.source_sharp_threshold] do
    let some d := (← getEnv).find? nm | throwError "missing {nm}"
    logInfo m!"{nm} LEVELS {repr d.levelParams} TYPE {repr d.type}"
    if nm == `SuperStandardIncidence.SourceStandard || nm == `SuperStandardIncidence.SourceSuperStandard || nm == `SuperStandardIncidence.mu || nm == `SuperStandardIncidence.SourceRows || nm == `SuperStandardIncidence.SourceCols || nm == `SuperStandardIncidence.sourceMatrix || nm == `SuperStandardIncidence.IndexOne then
      if let some v := d.value? then logInfo m!"{nm} VALUE {repr v}"
