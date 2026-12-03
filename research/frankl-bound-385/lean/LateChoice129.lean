import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate129:LateChoice:=⟨18,[]⟩
theorem candidateCheck129:candidate129.coarseCheck 129=true:=by decide +kernel
#print axioms candidateCheck129
end FranklRecovery.Features
