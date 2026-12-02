module
public import Challenge
open Lean Elab Command
run_cmd do
  for nm in [`Pancake.reverseAt,`Pancake.reversePerm,`Pancake.Deck,`Pancake.Deck.mk,`Pancake.Deck.pos,`Pancake.Deck.color,`Pancake.Deck.flip,`Pancake.SchreierState,`Pancake.schreierFlip,`Pancake.deckInner,`Pancake.deckNorm,`Pancake.deckMean,`Pancake.schreierNorm,`Pancake.schreierMean,`Pancake.sourceColors,`Pancake.sourceFullLap,`Pancake.sourceSchreierLap,`Pancake.sourceDeckEnergy,`Pancake.sourceSchEnergy,`Pancake.sourceFullRayleigh,`Pancake.sourceSchRayleigh,`Pancake.blanco_conjecture_5_1] do
    let some d := (← getEnv).find? nm | throwError "missing {nm}"
    logInfo m!"{nm} LEVELS {repr d.levelParams} TYPE {repr d.type}"
    if nm != `Pancake.blanco_conjecture_5_1 then
      if let some v := d.value? then logInfo m!"{nm} VALUE {repr v}"
