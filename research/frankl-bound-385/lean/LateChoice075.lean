import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate075:LateChoice:=⟨7,[5,6,8]⟩
theorem candidateCheck075:candidate075.coarseCheck 75=true:=by decide +kernel
#print axioms candidateCheck075
end FranklRecovery.Features
