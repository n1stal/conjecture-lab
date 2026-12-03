import RecoveredLateFilter
import RecoveredRowBlock0046
namespace FranklRecovery.Features
theorem rowBlockSound0046(i:Fin 8):(rowBlock0046 i).SemValid:=
  (rowBlock0046 i).semantics (rowBlockCheck0046 i)
#print axioms rowBlockSound0046
end FranklRecovery.Features
