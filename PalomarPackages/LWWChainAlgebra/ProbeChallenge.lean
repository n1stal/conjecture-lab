module
public import Challenge
open Lean Elab Command
run_cmd do
  for nm in [ `LWWAlgebraClaim.Grade, `LWWAlgebraClaim.Var, `LWWAlgebraClaim.pVar, `LWWAlgebraClaim.qVar, `LWWAlgebraClaim.baseVar, `LWWAlgebraClaim.gradeMonomial, `LWWAlgebraClaim.rk, `LWWAlgebraClaim.ChainsWithin, `LWWAlgebraClaim.chainWithinFintype, `LWWAlgebraClaim.termR, `LWWAlgebraClaim.literalNorm, `LWWAlgebraClaim.varList, `LWWAlgebraClaim.normalizedChainPolynomial, `LWWAlgebraClaim.lazzaro_wakefield_weiss_problem_4_2_corrected] do
    let some d := (← getEnv).find? nm | throwError "missing {nm}"
    logInfo m!"{nm} LEVELS {repr d.levelParams} TYPE {repr d.type}"
    if nm != `LWWAlgebraClaim.lazzaro_wakefield_weiss_problem_4_2_corrected then
      if let some v := d.value? then logInfo m!"{nm} VALUE {repr v}"
