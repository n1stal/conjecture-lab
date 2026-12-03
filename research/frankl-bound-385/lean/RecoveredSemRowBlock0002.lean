import RecoveredLateFilter
import RecoveredRowBlock0002
namespace FranklRecovery.Features
theorem rowBlockSound0002(i:Fin 8):(rowBlock0002 i).SemValid:=
  (rowBlock0002 i).semantics (rowBlockCheck0002 i)
#print axioms rowBlockSound0002
end FranklRecovery.Features
