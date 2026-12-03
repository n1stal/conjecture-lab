import RecoveredLateFilter
import RecoveredRowBlock0065
namespace FranklRecovery.Features
theorem rowBlockSound0065(i:Fin 8):(rowBlock0065 i).SemValid:=
  (rowBlock0065 i).semantics (rowBlockCheck0065 i)
#print axioms rowBlockSound0065
end FranklRecovery.Features
