import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate011:LateChoice:=⟨0,[1,9]⟩
theorem candidateCheck011:candidate011.coarseCheck 11=true:=by decide +kernel
#print axioms candidateCheck011
end FranklRecovery.Features
