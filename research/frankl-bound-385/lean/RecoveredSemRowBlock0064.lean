import RecoveredLateFilter
import RecoveredRowBlock0064
namespace FranklRecovery.Features
theorem rowBlockSound0064(i:Fin 8):(rowBlock0064 i).SemValid:=
  (rowBlock0064 i).semantics (rowBlockCheck0064 i)
#print axioms rowBlockSound0064
end FranklRecovery.Features
