import RecoveredLateFilter
import RecoveredRowBlock0066
namespace FranklRecovery.Features
theorem rowBlockSound0066(i:Fin 8):(rowBlock0066 i).SemValid:=
  (rowBlock0066 i).semantics (rowBlockCheck0066 i)
#print axioms rowBlockSound0066
end FranklRecovery.Features
