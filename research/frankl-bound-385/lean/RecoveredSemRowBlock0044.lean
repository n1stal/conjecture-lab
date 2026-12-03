import RecoveredLateFilter
import RecoveredRowBlock0044
namespace FranklRecovery.Features
theorem rowBlockSound0044(i:Fin 8):(rowBlock0044 i).SemValid:=
  (rowBlock0044 i).semantics (rowBlockCheck0044 i)
#print axioms rowBlockSound0044
end FranklRecovery.Features
