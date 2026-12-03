import RecoveredLateFilter
import RecoveredRowBlock0059
namespace FranklRecovery.Features
theorem rowBlockSound0059(i:Fin 8):(rowBlock0059 i).SemValid:=
  (rowBlock0059 i).semantics (rowBlockCheck0059 i)
#print axioms rowBlockSound0059
end FranklRecovery.Features
