import RecoveredLateFilter
import RecoveredRowBlock0042
namespace FranklRecovery.Features
theorem rowBlockSound0042(i:Fin 8):(rowBlock0042 i).SemValid:=
  (rowBlock0042 i).semantics (rowBlockCheck0042 i)
#print axioms rowBlockSound0042
end FranklRecovery.Features
