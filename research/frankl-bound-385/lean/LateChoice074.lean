import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate074:LateChoice:=⟨7,[5,6,8]⟩
theorem candidateCheck074:candidate074.coarseCheck 74=true:=by decide +kernel
#print axioms candidateCheck074
end FranklRecovery.Features
