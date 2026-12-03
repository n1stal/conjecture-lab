import RecoveredLateFilter
import RecoveredRowBlock0055
namespace FranklRecovery.Features
theorem rowBlockSound0055(i:Fin 8):(rowBlock0055 i).SemValid:=
  (rowBlock0055 i).semantics (rowBlockCheck0055 i)
#print axioms rowBlockSound0055
end FranklRecovery.Features
