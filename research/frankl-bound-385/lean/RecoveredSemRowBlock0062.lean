import RecoveredLateFilter
import RecoveredRowBlock0062
namespace FranklRecovery.Features
theorem rowBlockSound0062(i:Fin 8):(rowBlock0062 i).SemValid:=
  (rowBlock0062 i).semantics (rowBlockCheck0062 i)
#print axioms rowBlockSound0062
end FranklRecovery.Features
