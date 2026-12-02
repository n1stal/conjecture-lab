import Challenge
import Lean
open Lean Elab Command in
run_cmd do
  let names : List Name := [`FKM.SkewShape, `FKM.SkewShape.mk, `FKM.SkewShape.rows,
    `FKM.SkewShape.outer, `FKM.SkewShape.inner, `FKM.SkewShape.rows_pos,
    `FKM.SkewShape.outer_antitone, `FKM.SkewShape.inner_antitone,
    `FKM.SkewShape.outer_positive, `FKM.SkewShape.outer_zero, `FKM.SkewShape.inner_le,
    `FKM.SkewShape.cells, `FKM.SkewShape.CountMaps, `FKM.SkewShape.orderCount,
    `FKM.SkewShape.IsOrderPolynomial, `FKM.termPoly, `FKM.HasFKM,
    `FKM.Conjecture_6_9, `FKM.conjecture_6_9_false, `FKM.square_counterexamples]
  let env ← getEnv
  for n in names do
    let some c := env.find? n | throwError "missing {n}"
    IO.println s!"{n} LEVELS {repr c.levelParams} TYPE {repr c.type}"
    if let .defnInfo val := c then
      IO.println s!"{n} VALUE {repr val.value}"
