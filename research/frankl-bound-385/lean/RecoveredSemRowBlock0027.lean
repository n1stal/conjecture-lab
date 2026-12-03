import RecoveredLateFilter
import RecoveredRowBlock0027
namespace FranklRecovery.Features
theorem rowBlockSound0027(i:Fin 8):(rowBlock0027 i).SemValid:=
  (rowBlock0027 i).semantics (rowBlockCheck0027 i)
#print axioms rowBlockSound0027
end FranklRecovery.Features
