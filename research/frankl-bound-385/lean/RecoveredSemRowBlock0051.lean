import RecoveredLateFilter
import RecoveredRowBlock0051
namespace FranklRecovery.Features
theorem rowBlockSound0051(i:Fin 8):(rowBlock0051 i).SemValid:=
  (rowBlock0051 i).semantics (rowBlockCheck0051 i)
#print axioms rowBlockSound0051
end FranklRecovery.Features
