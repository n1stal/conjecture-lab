import RecoveredLateFilter
import RecoveredRowBlock0018
namespace FranklRecovery.Features
theorem rowBlockSound0018(i:Fin 8):(rowBlock0018 i).SemValid:=
  (rowBlock0018 i).semantics (rowBlockCheck0018 i)
#print axioms rowBlockSound0018
end FranklRecovery.Features
