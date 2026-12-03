import RecoveredLateFilter
import RecoveredRowBlock0068
namespace FranklRecovery.Features
theorem rowBlockSound0068(i:Fin 8):(rowBlock0068 i).SemValid:=
  (rowBlock0068 i).semantics (rowBlockCheck0068 i)
#print axioms rowBlockSound0068
end FranklRecovery.Features
