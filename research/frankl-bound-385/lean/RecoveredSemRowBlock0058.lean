import RecoveredLateFilter
import RecoveredRowBlock0058
namespace FranklRecovery.Features
theorem rowBlockSound0058(i:Fin 8):(rowBlock0058 i).SemValid:=
  (rowBlock0058 i).semantics (rowBlockCheck0058 i)
#print axioms rowBlockSound0058
end FranklRecovery.Features
