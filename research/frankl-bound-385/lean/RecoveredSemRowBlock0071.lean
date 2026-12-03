import RecoveredLateFilter
import RecoveredRowBlock0071
namespace FranklRecovery.Features
theorem rowBlockSound0071(i:Fin 8):(rowBlock0071 i).SemValid:=
  (rowBlock0071 i).semantics (rowBlockCheck0071 i)
#print axioms rowBlockSound0071
end FranklRecovery.Features
