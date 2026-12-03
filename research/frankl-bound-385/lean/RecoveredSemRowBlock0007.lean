import RecoveredLateFilter
import RecoveredRowBlock0007
namespace FranklRecovery.Features
theorem rowBlockSound0007(i:Fin 8):(rowBlock0007 i).SemValid:=
  (rowBlock0007 i).semantics (rowBlockCheck0007 i)
#print axioms rowBlockSound0007
end FranklRecovery.Features
