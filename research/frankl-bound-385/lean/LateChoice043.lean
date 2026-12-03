import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate043:LateChoice:=⟨9,[1,2,3,4,5,6,7]⟩
theorem candidateCheck043:candidate043.coarseCheck 43=true:=by decide +kernel
#print axioms candidateCheck043
end FranklRecovery.Features
