import RecoveredLateFilter
import RecoveredRowBlock0029
namespace FranklRecovery.Features
theorem rowBlockSound0029(i:Fin 8):(rowBlock0029 i).SemValid:=
  (rowBlock0029 i).semantics (rowBlockCheck0029 i)
#print axioms rowBlockSound0029
end FranklRecovery.Features
