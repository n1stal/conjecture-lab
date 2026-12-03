import RecoveredLateFilter
import RecoveredRowBlock0060
namespace FranklRecovery.Features
theorem rowBlockSound0060(i:Fin 8):(rowBlock0060 i).SemValid:=
  (rowBlock0060 i).semantics (rowBlockCheck0060 i)
#print axioms rowBlockSound0060
end FranklRecovery.Features
