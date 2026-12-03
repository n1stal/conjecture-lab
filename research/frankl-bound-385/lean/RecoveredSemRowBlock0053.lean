import RecoveredLateFilter
import RecoveredRowBlock0053
namespace FranklRecovery.Features
theorem rowBlockSound0053(i:Fin 8):(rowBlock0053 i).SemValid:=
  (rowBlock0053 i).semantics (rowBlockCheck0053 i)
#print axioms rowBlockSound0053
end FranklRecovery.Features
