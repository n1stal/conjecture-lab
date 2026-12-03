import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate060:LateChoice:=⟨7,[4,5,6]⟩
theorem candidateCheck060:candidate060.coarseCheck 60=true:=by decide +kernel
#print axioms candidateCheck060
end FranklRecovery.Features
