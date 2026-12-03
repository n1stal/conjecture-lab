import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate044:LateChoice:=⟨9,[1,2,3,4,5,6,7]⟩
theorem candidateCheck044:candidate044.coarseCheck 44=true:=by decide +kernel
#print axioms candidateCheck044
end FranklRecovery.Features
