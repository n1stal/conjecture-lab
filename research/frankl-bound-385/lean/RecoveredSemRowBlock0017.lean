import RecoveredLateFilter
import RecoveredRowBlock0017
namespace FranklRecovery.Features
theorem rowBlockSound0017(i:Fin 8):(rowBlock0017 i).SemValid:=
  (rowBlock0017 i).semantics (rowBlockCheck0017 i)
#print axioms rowBlockSound0017
end FranklRecovery.Features
