import RecoveredLateFilter
import RecoveredRowBlock0019
namespace FranklRecovery.Features
theorem rowBlockSound0019(i:Fin 8):(rowBlock0019 i).SemValid:=
  (rowBlock0019 i).semantics (rowBlockCheck0019 i)
#print axioms rowBlockSound0019
end FranklRecovery.Features
