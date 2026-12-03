import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate102:LateChoice:=⟨8,[]⟩
theorem candidateCheck102:candidate102.coarseCheck 102=true:=by decide +kernel
#print axioms candidateCheck102
end FranklRecovery.Features
