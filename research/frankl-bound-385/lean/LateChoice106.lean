import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate106:LateChoice:=⟨11,[10]⟩
theorem candidateCheck106:candidate106.coarseCheck 106=true:=by decide +kernel
#print axioms candidateCheck106
end FranklRecovery.Features
