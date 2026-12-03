import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate040:LateChoice:=⟨9,[1,2,3,4,7]⟩
theorem candidateCheck040:candidate040.coarseCheck 40=true:=by decide +kernel
#print axioms candidateCheck040
end FranklRecovery.Features
