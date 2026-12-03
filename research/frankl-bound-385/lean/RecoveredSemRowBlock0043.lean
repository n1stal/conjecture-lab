import RecoveredLateFilter
import RecoveredRowBlock0043
namespace FranklRecovery.Features
theorem rowBlockSound0043(i:Fin 8):(rowBlock0043 i).SemValid:=
  (rowBlock0043 i).semantics (rowBlockCheck0043 i)
#print axioms rowBlockSound0043
end FranklRecovery.Features
