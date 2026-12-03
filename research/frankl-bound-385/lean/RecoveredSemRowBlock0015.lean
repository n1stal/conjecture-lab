import RecoveredLateFilter
import RecoveredRowBlock0015
namespace FranklRecovery.Features
theorem rowBlockSound0015(i:Fin 8):(rowBlock0015 i).SemValid:=
  (rowBlock0015 i).semantics (rowBlockCheck0015 i)
#print axioms rowBlockSound0015
end FranklRecovery.Features
