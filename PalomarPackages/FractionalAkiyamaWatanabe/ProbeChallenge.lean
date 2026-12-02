module
public import Challenge
open Lean Elab Command
run_cmd do
  for nm in [`FractionalForest.OnSegment, `FractionalForest.StraightLinePlanar, `FractionalForest.MeasurableArborization, `FractionalForest.sourceFractionalVertexArboricity, `FractionalForest.bipartitePlanarArboricityValues, `FractionalForest.fractional_akiyama_watanabe_false, `FractionalForest.fractional_akiyama_watanabe_exact, `FractionalForest.triangle_free_planar_no_uniform_gap, `FractionalForest.bipartite_planar_arboricity_supremum_two] do
    let some d := (← getEnv).find? nm | throwError "missing {nm}"
    logInfo m!"{nm} LEVELS {repr d.levelParams} TYPE {repr d.type}"
    if nm == `FractionalForest.OnSegment || nm == `FractionalForest.StraightLinePlanar || nm == `FractionalForest.MeasurableArborization || nm == `FractionalForest.sourceFractionalVertexArboricity || nm == `FractionalForest.bipartitePlanarArboricityValues then
      if let some v := d.value? then logInfo m!"{nm} VALUE {repr v}"
