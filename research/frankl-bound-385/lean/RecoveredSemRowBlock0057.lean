import RecoveredLateFilter
import RecoveredRowBlock0057
namespace FranklRecovery.Features
theorem rowBlockSound0057(i:Fin 8):(rowBlock0057 i).SemValid:=
  (rowBlock0057 i).semantics (rowBlockCheck0057 i)
#print axioms rowBlockSound0057
end FranklRecovery.Features
