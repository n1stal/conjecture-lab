import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate082:LateChoice:=⟨8,[7]⟩
theorem candidateCheck082:candidate082.coarseCheck 82=true:=by decide +kernel
#print axioms candidateCheck082
end FranklRecovery.Features
