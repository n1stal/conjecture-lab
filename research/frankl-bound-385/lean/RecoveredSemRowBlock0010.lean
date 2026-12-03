import RecoveredLateFilter
import RecoveredRowBlock0010
namespace FranklRecovery.Features
theorem rowBlockSound0010(i:Fin 8):(rowBlock0010 i).SemValid:=
  (rowBlock0010 i).semantics (rowBlockCheck0010 i)
#print axioms rowBlockSound0010
end FranklRecovery.Features
