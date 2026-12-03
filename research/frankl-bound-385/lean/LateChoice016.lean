import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate016:LateChoice:=⟨9,[0,1]⟩
theorem candidateCheck016:candidate016.coarseCheck 16=true:=by decide +kernel
#print axioms candidateCheck016
end FranklRecovery.Features
