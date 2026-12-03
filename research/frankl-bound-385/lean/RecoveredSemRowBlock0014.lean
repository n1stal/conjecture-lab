import RecoveredLateFilter
import RecoveredRowBlock0014
namespace FranklRecovery.Features
theorem rowBlockSound0014(i:Fin 8):(rowBlock0014 i).SemValid:=
  (rowBlock0014 i).semantics (rowBlockCheck0014 i)
#print axioms rowBlockSound0014
end FranklRecovery.Features
