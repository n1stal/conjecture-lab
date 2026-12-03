import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate128:LateChoice:=⟨18,[]⟩
theorem candidateCheck128:candidate128.coarseCheck 128=true:=by decide +kernel
#print axioms candidateCheck128
end FranklRecovery.Features
