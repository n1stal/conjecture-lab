import RecoveredLateFilter
import RecoveredRowBlock0069
namespace FranklRecovery.Features
theorem rowBlockSound0069(i:Fin 8):(rowBlock0069 i).SemValid:=
  (rowBlock0069 i).semantics (rowBlockCheck0069 i)
#print axioms rowBlockSound0069
end FranklRecovery.Features
