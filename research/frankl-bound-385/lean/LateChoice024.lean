import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate024:LateChoice:=⟨1,[]⟩
theorem candidateCheck024:candidate024.coarseCheck 24=true:=by decide +kernel
#print axioms candidateCheck024
end FranklRecovery.Features
