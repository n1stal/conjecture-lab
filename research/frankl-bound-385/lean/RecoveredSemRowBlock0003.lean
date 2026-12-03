import RecoveredLateFilter
import RecoveredRowBlock0003
namespace FranklRecovery.Features
theorem rowBlockSound0003(i:Fin 8):(rowBlock0003 i).SemValid:=
  (rowBlock0003 i).semantics (rowBlockCheck0003 i)
#print axioms rowBlockSound0003
end FranklRecovery.Features
