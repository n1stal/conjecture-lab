import RecoveredLateFilter
import RecoveredRowBlock0038
namespace FranklRecovery.Features
theorem rowBlockSound0038(i:Fin 8):(rowBlock0038 i).SemValid:=
  (rowBlock0038 i).semantics (rowBlockCheck0038 i)
#print axioms rowBlockSound0038
end FranklRecovery.Features
