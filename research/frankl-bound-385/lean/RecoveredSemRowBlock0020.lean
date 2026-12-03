import RecoveredLateFilter
import RecoveredRowBlock0020
namespace FranklRecovery.Features
theorem rowBlockSound0020(i:Fin 8):(rowBlock0020 i).SemValid:=
  (rowBlock0020 i).semantics (rowBlockCheck0020 i)
#print axioms rowBlockSound0020
end FranklRecovery.Features
