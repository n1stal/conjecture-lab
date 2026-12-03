import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate108:LateChoice:=⟨11,[10]⟩
theorem candidateCheck108:candidate108.coarseCheck 108=true:=by decide +kernel
#print axioms candidateCheck108
end FranklRecovery.Features
