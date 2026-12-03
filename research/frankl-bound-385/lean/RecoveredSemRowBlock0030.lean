import RecoveredLateFilter
import RecoveredRowBlock0030
namespace FranklRecovery.Features
theorem rowBlockSound0030(i:Fin 8):(rowBlock0030 i).SemValid:=
  (rowBlock0030 i).semantics (rowBlockCheck0030 i)
#print axioms rowBlockSound0030
end FranklRecovery.Features
