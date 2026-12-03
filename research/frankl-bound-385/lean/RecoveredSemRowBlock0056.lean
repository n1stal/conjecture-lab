import RecoveredLateFilter
import RecoveredRowBlock0056
namespace FranklRecovery.Features
theorem rowBlockSound0056(i:Fin 8):(rowBlock0056 i).SemValid:=
  (rowBlock0056 i).semantics (rowBlockCheck0056 i)
#print axioms rowBlockSound0056
end FranklRecovery.Features
