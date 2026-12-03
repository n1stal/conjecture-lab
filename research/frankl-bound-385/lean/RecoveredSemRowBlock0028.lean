import RecoveredLateFilter
import RecoveredRowBlock0028
namespace FranklRecovery.Features
theorem rowBlockSound0028(i:Fin 8):(rowBlock0028 i).SemValid:=
  (rowBlock0028 i).semantics (rowBlockCheck0028 i)
#print axioms rowBlockSound0028
end FranklRecovery.Features
