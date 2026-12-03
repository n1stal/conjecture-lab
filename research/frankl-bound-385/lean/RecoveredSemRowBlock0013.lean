import RecoveredLateFilter
import RecoveredRowBlock0013
namespace FranklRecovery.Features
theorem rowBlockSound0013(i:Fin 8):(rowBlock0013 i).SemValid:=
  (rowBlock0013 i).semantics (rowBlockCheck0013 i)
#print axioms rowBlockSound0013
end FranklRecovery.Features
