import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate051:LateChoice:=⟨7,[2,3,4,5,6,9]⟩
theorem candidateCheck051:candidate051.coarseCheck 51=true:=by decide +kernel
#print axioms candidateCheck051
end FranklRecovery.Features
