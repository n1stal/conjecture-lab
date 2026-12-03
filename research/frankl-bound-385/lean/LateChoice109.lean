import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate109:LateChoice:=⟨11,[10]⟩
theorem candidateCheck109:candidate109.coarseCheck 109=true:=by decide +kernel
#print axioms candidateCheck109
end FranklRecovery.Features
