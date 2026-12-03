import RecoveredLateFilter
import RecoveredRowBlock0067
namespace FranklRecovery.Features
theorem rowBlockSound0067(i:Fin 8):(rowBlock0067 i).SemValid:=
  (rowBlock0067 i).semantics (rowBlockCheck0067 i)
#print axioms rowBlockSound0067
end FranklRecovery.Features
