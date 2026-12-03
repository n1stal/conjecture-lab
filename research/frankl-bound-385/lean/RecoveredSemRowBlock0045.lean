import RecoveredLateFilter
import RecoveredRowBlock0045
namespace FranklRecovery.Features
theorem rowBlockSound0045(i:Fin 8):(rowBlock0045 i).SemValid:=
  (rowBlock0045 i).semantics (rowBlockCheck0045 i)
#print axioms rowBlockSound0045
end FranklRecovery.Features
