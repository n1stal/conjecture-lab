import RecoveredLateFilter
import RecoveredRowBlock0048
namespace FranklRecovery.Features
theorem rowBlockSound0048(i:Fin 8):(rowBlock0048 i).SemValid:=
  (rowBlock0048 i).semantics (rowBlockCheck0048 i)
#print axioms rowBlockSound0048
end FranklRecovery.Features
