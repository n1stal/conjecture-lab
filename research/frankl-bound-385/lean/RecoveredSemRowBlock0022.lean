import RecoveredLateFilter
import RecoveredRowBlock0022
namespace FranklRecovery.Features
theorem rowBlockSound0022(i:Fin 8):(rowBlock0022 i).SemValid:=
  (rowBlock0022 i).semantics (rowBlockCheck0022 i)
#print axioms rowBlockSound0022
end FranklRecovery.Features
