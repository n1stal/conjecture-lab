import RecoveredLateFilter
import RecoveredRowBlock0012
namespace FranklRecovery.Features
theorem rowBlockSound0012(i:Fin 8):(rowBlock0012 i).SemValid:=
  (rowBlock0012 i).semantics (rowBlockCheck0012 i)
#print axioms rowBlockSound0012
end FranklRecovery.Features
