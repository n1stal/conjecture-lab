import RecoveredLateFilter
import RecoveredRowBlock0047
namespace FranklRecovery.Features
theorem rowBlockSound0047(i:Fin 8):(rowBlock0047 i).SemValid:=
  (rowBlock0047 i).semantics (rowBlockCheck0047 i)
#print axioms rowBlockSound0047
end FranklRecovery.Features
