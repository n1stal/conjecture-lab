import RecoveredLateFilter
import RecoveredRowBlock0033
namespace FranklRecovery.Features
theorem rowBlockSound0033(i:Fin 8):(rowBlock0033 i).SemValid:=
  (rowBlock0033 i).semantics (rowBlockCheck0033 i)
#print axioms rowBlockSound0033
end FranklRecovery.Features
