import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate037:LateChoice:=⟨1,[2,3,9]⟩
theorem candidateCheck037:candidate037.coarseCheck 37=true:=by decide +kernel
#print axioms candidateCheck037
end FranklRecovery.Features
