import RecoveredLateFilter
import RecoveredRowBlock0021
namespace FranklRecovery.Features
theorem rowBlockSound0021(i:Fin 8):(rowBlock0021 i).SemValid:=
  (rowBlock0021 i).semantics (rowBlockCheck0021 i)
#print axioms rowBlockSound0021
end FranklRecovery.Features
