import RecoveredLateFilter
import RecoveredRowBlock0063
namespace FranklRecovery.Features
theorem rowBlockSound0063(i:Fin 8):(rowBlock0063 i).SemValid:=
  (rowBlock0063 i).semantics (rowBlockCheck0063 i)
#print axioms rowBlockSound0063
end FranklRecovery.Features
