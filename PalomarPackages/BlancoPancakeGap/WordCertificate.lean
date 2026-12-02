module

public import ThinPatterns
public import PackedCheck

@[expose] public section

-- These options govern style-only diagnostics, not kernel or axiom checking.
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false
namespace Pancake
open scoped BigOperators
open Finset
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

structure WordCert (m t:ℕ) (pool:List (Fin 5)) where
  val : List (Fin 5)→ℕ
  correct : ∀ w, w.length=m→w.Perm pool→
    0<val w ∧ ((List.range m).map fun k=>weightA (prefixA (k+1) w)*val (flipA (k+1) w)).sum ≤(m*100000000-t)*val w

def WordCert.ofTrie (m t:ℕ) (pool:List (Fin 5)) (root:WordTrie)
    (h:verifyTrie m t pool root=true):WordCert m t pool :=
  ⟨root.lookup, fun w hl hp=>verifyTrie_correct m t pool root w hl hp h⟩

def WordCert.ofPacked (m t:ℕ) (pool:List (Fin 5)) (val:List (Fin 5)→ℕ)
    (h:checkPacked m t val m pool []=true):WordCert m t pool :=
  ⟨val, fun w hl hp=>packed_correct m t val pool w hl hp h⟩

end
end Pancake
