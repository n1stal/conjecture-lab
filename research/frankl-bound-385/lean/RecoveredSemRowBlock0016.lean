import RecoveredLateFilter
import RecoveredRowBlock0016
namespace FranklRecovery.Features
theorem rowBlockSound0016(i:Fin 8):(rowBlock0016 i).SemValid:=
  (rowBlock0016 i).semantics (rowBlockCheck0016 i)
#print axioms rowBlockSound0016
end FranklRecovery.Features
