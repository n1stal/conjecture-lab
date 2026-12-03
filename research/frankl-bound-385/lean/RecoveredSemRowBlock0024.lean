import RecoveredLateFilter
import RecoveredRowBlock0024
namespace FranklRecovery.Features
theorem rowBlockSound0024(i:Fin 8):(rowBlock0024 i).SemValid:=
  (rowBlock0024 i).semantics (rowBlockCheck0024 i)
#print axioms rowBlockSound0024
end FranklRecovery.Features
