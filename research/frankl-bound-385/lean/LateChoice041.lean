import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate041:LateChoice:=⟨9,[1,2,3,4,5,6,7]⟩
theorem candidateCheck041:candidate041.coarseCheck 41=true:=by decide +kernel
#print axioms candidateCheck041
end FranklRecovery.Features
