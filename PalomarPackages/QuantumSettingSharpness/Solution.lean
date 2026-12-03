module
public import SettingSolution
@[expose] public section
namespace SettingSharp
open scoped BigOperators
noncomputable section
theorem palomar_main_result (X A B:ℕ)(hx:2≤X)(ha:2≤A)(hb:2≤B):
    ∃ p:Beh (Fin X) (Fin (cutoff X A)) (Fin A) (Fin B),
      RealQuantum p ∧ ¬Local p ∧
      (∀ y:Fin (cutoff X A),Local (restrict y p)) ∧
      (∀ S:Set (Fin (cutoff X A)),S≠Set.univ→
          Local (fun x (y:S) a b=>p x y.val a b)):= quantum_cutoff_sharp X A B hx ha hb
#print axioms palomar_main_result
end
end SettingSharp
