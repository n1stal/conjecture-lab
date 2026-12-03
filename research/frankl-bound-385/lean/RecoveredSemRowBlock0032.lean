import RecoveredLateFilter
import RecoveredRowBlock0032
namespace FranklRecovery.Features
theorem rowBlockSound0032(i:Fin 8):(rowBlock0032 i).SemValid:=
  (rowBlock0032 i).semantics (rowBlockCheck0032 i)
#print axioms rowBlockSound0032
end FranklRecovery.Features
