import RecoveredLateFilter
import RecoveredRowBlock0006
namespace FranklRecovery.Features
theorem rowBlockSound0006(i:Fin 8):(rowBlock0006 i).SemValid:=
  (rowBlock0006 i).semantics (rowBlockCheck0006 i)
#print axioms rowBlockSound0006
end FranklRecovery.Features
