import RecoveredLateFilter
import RecoveredRowBlock0037
namespace FranklRecovery.Features
theorem rowBlockSound0037(i:Fin 8):(rowBlock0037 i).SemValid:=
  (rowBlock0037 i).semantics (rowBlockCheck0037 i)
#print axioms rowBlockSound0037
end FranklRecovery.Features
