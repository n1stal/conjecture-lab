import RecoveredLateFilter
import RecoveredRowBlock0072
namespace FranklRecovery.Features
theorem rowBlockSound0072(i:Fin 8):(rowBlock0072 i).SemValid:=
  (rowBlock0072 i).semantics (rowBlockCheck0072 i)
#print axioms rowBlockSound0072
end FranklRecovery.Features
