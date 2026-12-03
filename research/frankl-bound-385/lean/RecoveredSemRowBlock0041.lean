import RecoveredLateFilter
import RecoveredRowBlock0041
namespace FranklRecovery.Features
theorem rowBlockSound0041(i:Fin 8):(rowBlock0041 i).SemValid:=
  (rowBlock0041 i).semantics (rowBlockCheck0041 i)
#print axioms rowBlockSound0041
end FranklRecovery.Features
