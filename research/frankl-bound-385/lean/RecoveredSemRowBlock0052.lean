import RecoveredLateFilter
import RecoveredRowBlock0052
namespace FranklRecovery.Features
theorem rowBlockSound0052(i:Fin 8):(rowBlock0052 i).SemValid:=
  (rowBlock0052 i).semantics (rowBlockCheck0052 i)
#print axioms rowBlockSound0052
end FranklRecovery.Features
