import RecoveredLateFilter
import RecoveredRowBlock0034
namespace FranklRecovery.Features
theorem rowBlockSound0034(i:Fin 8):(rowBlock0034 i).SemValid:=
  (rowBlock0034 i).semantics (rowBlockCheck0034 i)
#print axioms rowBlockSound0034
end FranklRecovery.Features
