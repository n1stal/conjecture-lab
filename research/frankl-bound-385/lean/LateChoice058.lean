import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate058:LateChoice:=⟨7,[3,4,5,6]⟩
theorem candidateCheck058:candidate058.coarseCheck 58=true:=by decide +kernel
#print axioms candidateCheck058
end FranklRecovery.Features
