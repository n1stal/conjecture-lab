import RecoveredLateFilter
import RecoveredRowBlock0061
namespace FranklRecovery.Features
theorem rowBlockSound0061(i:Fin 8):(rowBlock0061 i).SemValid:=
  (rowBlock0061 i).semantics (rowBlockCheck0061 i)
#print axioms rowBlockSound0061
end FranklRecovery.Features
