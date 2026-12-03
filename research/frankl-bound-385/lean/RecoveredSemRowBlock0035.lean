import RecoveredLateFilter
import RecoveredRowBlock0035
namespace FranklRecovery.Features
theorem rowBlockSound0035(i:Fin 8):(rowBlock0035 i).SemValid:=
  (rowBlock0035 i).semantics (rowBlockCheck0035 i)
#print axioms rowBlockSound0035
end FranklRecovery.Features
