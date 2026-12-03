import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate123:LateChoice:=⟨17,[13,14,15,16]⟩
theorem candidateCheck123:candidate123.coarseCheck 123=true:=by decide +kernel
#print axioms candidateCheck123
end FranklRecovery.Features
