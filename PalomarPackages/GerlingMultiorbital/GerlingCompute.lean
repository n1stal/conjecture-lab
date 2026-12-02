module
public import GerlingPoly
@[expose] public section
namespace Gerling
open Finset
set_option maxRecDepth 20000
set_option maxHeartbeats 0

def coeffEq (y a:ℕ):Prop :=
    3*coeffNatural graphA y a+coeffNatural graphQA y a =
    3*coeffNatural graphB y a+coeffNatural graphQB y a

instance coeffEq_decidable (y a:ℕ):Decidable (coeffEq y a):=by
  unfold coeffEq
  infer_instance

theorem one_check : coeffEq 1 5 := by decide

theorem all_finite_checks : ∀ y:Fin 17,∀ a:Fin 9,coeffEq y.val a.val := by decide

theorem orbital_failure_count :
    (∑a∈range 9,(coeffNatural graphA 1 a+coeffNatural graphQA 1 a)*1^a) ≠
    (∑a∈range 9,(coeffNatural graphB 1 a+coeffNatural graphQB 1 a)*1^a) := by decide

#print axioms all_finite_checks
#print axioms orbital_failure_count
end Gerling
