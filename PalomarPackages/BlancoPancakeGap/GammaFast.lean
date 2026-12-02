module

public import GammaCertificate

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
set_option maxHeartbeats 1200000

def GammaRowCheck (n t:ℕ)(V:ℕ→ℕ→ℕ)(a:Fin n):Prop:=
  ∀ b:Fin n,a.val< b.val→0< V a.val b.val ∧
    ((List.finRange n).map (fun k=>gammaWeight a.val b.val k.val*gammaTarget V a.val b.val k.val)).sum≤
      (n*100000000-t)*V a.val b.val

instance (n t:ℕ)(V:ℕ→ℕ→ℕ)(a:Fin n):Decidable (GammaRowCheck n t V a):=by
  unfold GammaRowCheck
  infer_instance

theorem gammaRows_to_certificate (n t:ℕ)(V:ℕ→ℕ→ℕ)
    (h:∀a:Fin n,GammaRowCheck n t V a):GammaCertificate n t V:=by
  intro a b hab
  have he:=h a b hab
  refine ⟨he.1,?_⟩
  have hsum:((List.finRange n).map (fun k=>gammaWeight a.val b.val k.val*gammaTarget V a.val b.val k.val)).sum=
     ∑k:Fin n,gammaWeight a.val b.val k.val*gammaTarget V a.val b.val k.val:=by
    rw [←List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]
  rw [←hsum]
  exact he.2

end Pancake
