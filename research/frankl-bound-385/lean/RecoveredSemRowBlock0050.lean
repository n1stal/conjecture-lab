import RecoveredLateFilter
import RecoveredRowBlock0050
namespace FranklRecovery.Features
theorem rowBlockSound0050(i:Fin 8):(rowBlock0050 i).SemValid:=
  (rowBlock0050 i).semantics (rowBlockCheck0050 i)
#print axioms rowBlockSound0050
end FranklRecovery.Features
