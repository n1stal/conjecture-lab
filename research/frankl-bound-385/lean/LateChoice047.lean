import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate047:LateChoice:=⟨7,[2,3,4,5,6,9]⟩
theorem candidateCheck047:candidate047.coarseCheck 47=true:=by decide +kernel
#print axioms candidateCheck047
end FranklRecovery.Features
