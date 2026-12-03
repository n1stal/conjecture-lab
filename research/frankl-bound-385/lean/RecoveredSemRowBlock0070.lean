import RecoveredLateFilter
import RecoveredRowBlock0070
namespace FranklRecovery.Features
theorem rowBlockSound0070(i:Fin 8):(rowBlock0070 i).SemValid:=
  (rowBlock0070 i).semantics (rowBlockCheck0070 i)
#print axioms rowBlockSound0070
end FranklRecovery.Features
