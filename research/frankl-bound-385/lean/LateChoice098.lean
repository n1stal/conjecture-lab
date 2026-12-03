import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate098:LateChoice:=⟨8,[]⟩
theorem candidateCheck098:candidate098.coarseCheck 98=true:=by decide +kernel
#print axioms candidateCheck098
end FranklRecovery.Features
