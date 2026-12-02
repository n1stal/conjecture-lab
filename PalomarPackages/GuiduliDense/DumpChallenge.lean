import Challenge
open Lean Elab Command
run_cmd
  for n in [`Guiduli.dense_family,`Guiduli.unbounded_counterexamples,`Guiduli.adjAction,`Guiduli.qform,`Guiduli.Largest,`Guiduli.TwoColorable,`Guiduli.Vertex,`Guiduli.family,`Guiduli.familyDec] do
    let c ← getConstInfo n
    logInfo m!"TYPE {n}: {repr c.type}"
    if !c.isTheorem then logInfo m!"VALUE {n}: {repr c.value?}"
