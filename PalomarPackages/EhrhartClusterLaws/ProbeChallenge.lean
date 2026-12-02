module
public import Challenge
open Lean Elab Command
run_cmd do
  for nm in [`BraunQuestion.castZ,`BraunQuestion.hull,`BraunQuestion.coeff,`BraunQuestion.prob,`BraunQuestion.laws,`BraunQuestion.body,`BraunQuestion.slices,`BraunQuestion.mixed,`BraunQuestion.Model,`BraunQuestion.Model.mk,`BraunQuestion.Model.vector,`BraunQuestion.rounded,`BraunQuestion.pairProb,`BraunQuestion.Model.realizes,`BraunQuestion.finiteIntervalBody,`BraunQuestion.finiteIntervalSlices,`BraunQuestion.finiteIntervalVector,`BraunQuestion.finiteIntervalLaws,`BraunQuestion.braun_question_5_3,`BraunQuestion.braun_question_5_3_interval_closure] do
    let some d := (← getEnv).find? nm | throwError "missing {nm}"
    logInfo m!"{nm} LEVELS {repr d.levelParams} TYPE {repr d.type}"
    if nm != `BraunQuestion.braun_question_5_3 && nm != `BraunQuestion.braun_question_5_3_interval_closure then
      if let some v := d.value? then logInfo m!"{nm} VALUE {repr v}"
