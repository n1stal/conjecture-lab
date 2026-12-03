import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate015:LateChoice:=⟨9,[0,1]⟩
theorem candidateCheck015:candidate015.coarseCheck 15=true:=by decide +kernel
#print axioms candidateCheck015
end FranklRecovery.Features
