import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate168:LateChoice:=⟨29,[26,27,30,31]⟩
theorem candidateCheck168:candidate168.coarseCheck 168=true:=by decide +kernel
#print axioms candidateCheck168
end FranklRecovery.Features
