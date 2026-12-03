import RecoveredLateFilter
import RecoveredRowBlock0001
namespace FranklRecovery.Features
theorem rowBlockSound0001(i:Fin 8):(rowBlock0001 i).SemValid:=
  (rowBlock0001 i).semantics (rowBlockCheck0001 i)
#print axioms rowBlockSound0001
end FranklRecovery.Features
