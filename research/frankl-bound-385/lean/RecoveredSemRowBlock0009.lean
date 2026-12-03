import RecoveredLateFilter
import RecoveredRowBlock0009
namespace FranklRecovery.Features
theorem rowBlockSound0009(i:Fin 8):(rowBlock0009 i).SemValid:=
  (rowBlock0009 i).semantics (rowBlockCheck0009 i)
#print axioms rowBlockSound0009
end FranklRecovery.Features
