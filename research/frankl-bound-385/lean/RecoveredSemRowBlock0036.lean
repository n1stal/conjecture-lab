import RecoveredLateFilter
import RecoveredRowBlock0036
namespace FranklRecovery.Features
theorem rowBlockSound0036(i:Fin 8):(rowBlock0036 i).SemValid:=
  (rowBlock0036 i).semantics (rowBlockCheck0036 i)
#print axioms rowBlockSound0036
end FranklRecovery.Features
