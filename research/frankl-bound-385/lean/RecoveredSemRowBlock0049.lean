import RecoveredLateFilter
import RecoveredRowBlock0049
namespace FranklRecovery.Features
theorem rowBlockSound0049(i:Fin 8):(rowBlock0049 i).SemValid:=
  (rowBlock0049 i).semantics (rowBlockCheck0049 i)
#print axioms rowBlockSound0049
end FranklRecovery.Features
