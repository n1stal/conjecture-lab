import RecoveredLateFilter
import RecoveredRowBlock0025
namespace FranklRecovery.Features
theorem rowBlockSound0025(i:Fin 8):(rowBlock0025 i).SemValid:=
  (rowBlock0025 i).semantics (rowBlockCheck0025 i)
#print axioms rowBlockSound0025
end FranklRecovery.Features
