import RecoveredLateFilter
import RecoveredRowBlock0026
namespace FranklRecovery.Features
theorem rowBlockSound0026(i:Fin 8):(rowBlock0026 i).SemValid:=
  (rowBlock0026 i).semantics (rowBlockCheck0026 i)
#print axioms rowBlockSound0026
end FranklRecovery.Features
