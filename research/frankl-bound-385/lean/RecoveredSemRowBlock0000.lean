import RecoveredLateFilter
import RecoveredRowBlock0000
namespace FranklRecovery.Features
theorem rowBlockSound0000(i:Fin 8):(rowBlock0000 i).SemValid:=
  (rowBlock0000 i).semantics (rowBlockCheck0000 i)
#print axioms rowBlockSound0000
end FranklRecovery.Features
