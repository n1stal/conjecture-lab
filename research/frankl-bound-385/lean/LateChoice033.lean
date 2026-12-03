import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate033:LateChoice:=⟨1,[2]⟩
theorem candidateCheck033:candidate033.coarseCheck 33=true:=by decide +kernel
#print axioms candidateCheck033
end FranklRecovery.Features
