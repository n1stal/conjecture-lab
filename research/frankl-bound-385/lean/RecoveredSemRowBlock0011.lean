import RecoveredLateFilter
import RecoveredRowBlock0011
namespace FranklRecovery.Features
theorem rowBlockSound0011(i:Fin 8):(rowBlock0011 i).SemValid:=
  (rowBlock0011 i).semantics (rowBlockCheck0011 i)
#print axioms rowBlockSound0011
end FranklRecovery.Features
