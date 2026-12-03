import RecoveredLateFilter
import RecoveredRowBlock0031
namespace FranklRecovery.Features
theorem rowBlockSound0031(i:Fin 8):(rowBlock0031 i).SemValid:=
  (rowBlock0031 i).semantics (rowBlockCheck0031 i)
#print axioms rowBlockSound0031
end FranklRecovery.Features
