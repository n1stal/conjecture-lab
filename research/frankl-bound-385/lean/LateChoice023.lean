import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate023:LateChoice:=⟨1,[]⟩
theorem candidateCheck023:candidate023.coarseCheck 23=true:=by decide +kernel
#print axioms candidateCheck023
end FranklRecovery.Features
