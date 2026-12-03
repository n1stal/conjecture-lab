import RecoveredLateFilter
import RecoveredRowBlock0004
namespace FranklRecovery.Features
theorem rowBlockSound0004(i:Fin 8):(rowBlock0004 i).SemValid:=
  (rowBlock0004 i).semantics (rowBlockCheck0004 i)
#print axioms rowBlockSound0004
end FranklRecovery.Features
