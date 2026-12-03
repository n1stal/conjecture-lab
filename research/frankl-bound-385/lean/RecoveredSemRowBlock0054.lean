import RecoveredLateFilter
import RecoveredRowBlock0054
namespace FranklRecovery.Features
theorem rowBlockSound0054(i:Fin 8):(rowBlock0054 i).SemValid:=
  (rowBlock0054 i).semantics (rowBlockCheck0054 i)
#print axioms rowBlockSound0054
end FranklRecovery.Features
