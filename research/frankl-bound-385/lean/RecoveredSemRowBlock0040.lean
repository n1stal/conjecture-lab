import RecoveredLateFilter
import RecoveredRowBlock0040
namespace FranklRecovery.Features
theorem rowBlockSound0040(i:Fin 8):(rowBlock0040 i).SemValid:=
  (rowBlock0040 i).semantics (rowBlockCheck0040 i)
#print axioms rowBlockSound0040
end FranklRecovery.Features
