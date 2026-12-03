import RecoveredLateFilter
import RecoveredRowBlock0039
namespace FranklRecovery.Features
theorem rowBlockSound0039(i:Fin 8):(rowBlock0039 i).SemValid:=
  (rowBlock0039 i).semantics (rowBlockCheck0039 i)
#print axioms rowBlockSound0039
end FranklRecovery.Features
