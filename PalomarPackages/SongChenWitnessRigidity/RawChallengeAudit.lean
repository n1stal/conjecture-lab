module
public import Challenge
public import Lean
@[expose] public section
open Lean
partial def neutralBinder : Expr → Expr
  | .app f a => .app (neutralBinder f) (neutralBinder a)
  | .lam _ t b bi => .lam .anonymous (neutralBinder t) (neutralBinder b) bi
  | .forallE _ t b bi => .forallE .anonymous (neutralBinder t) (neutralBinder b) bi
  | .letE _ t v b nd => .letE .anonymous (neutralBinder t) (neutralBinder v) (neutralBinder b) nd
  | .mdata d e => .mdata d (neutralBinder e)
  | .proj n i e => .proj n i (neutralBinder e)
  | e => e
open Elab Command in
run_cmd do
  let env ← getEnv
  for root in [`SongChen.conjecture12,`SongChen.conjecture13_subspace] do
    let some target := env.find? root | throwError "missing {root}"
    logInfo m!"{root}: levels {repr target.levelParams} type {repr (neutralBinder target.type)}"
    let localName := fun n : Name => (`SongChen).isPrefixOf n
    let mut queue := target.type.getUsedConstants.toList.filter localName
    let mut checked : List Name := []
    for _ in [:3000] do
      match queue with
      | [] => break
      | n::ns =>
        queue := ns
        unless checked.contains n do
          checked := n::checked
          let some ci := env.find? n | throwError "missing {n}"
          logInfo m!"{n}: levels {repr ci.levelParams} type {repr (neutralBinder ci.type)} value {repr (ci.value?.map neutralBinder)}"
          queue := queue ++ (ci.type.getUsedConstants.toList.filter localName)
          if let some v := ci.value? then queue := queue ++ (v.getUsedConstants.toList.filter localName)
    unless queue.isEmpty do throwError "traversal unfinished"
    logInfo m!"checked {checked.length}"
