import RecoveredLateFilter
import RecoveredRowBlock0008
namespace FranklRecovery.Features
theorem rowBlockSound0008(i:Fin 8):(rowBlock0008 i).SemValid:=
  (rowBlock0008 i).semantics (rowBlockCheck0008 i)
#print axioms rowBlockSound0008
end FranklRecovery.Features
