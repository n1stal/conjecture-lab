import RecoveredLateFilter
import RecoveredRowBlock0005
namespace FranklRecovery.Features
theorem rowBlockSound0005(i:Fin 8):(rowBlock0005 i).SemValid:=
  (rowBlock0005 i).semantics (rowBlockCheck0005 i)
#print axioms rowBlockSound0005
end FranklRecovery.Features
