import RecoveredLateFilter
import RecoveredRowBlock0023
namespace FranklRecovery.Features
theorem rowBlockSound0023(i:Fin 8):(rowBlock0023 i).SemValid:=
  (rowBlock0023 i).semantics (rowBlockCheck0023 i)
#print axioms rowBlockSound0023
end FranklRecovery.Features
