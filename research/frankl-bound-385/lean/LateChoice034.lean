import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate034:LateChoice:=⟨1,[2]⟩
theorem candidateCheck034:candidate034.coarseCheck 34=true:=by decide +kernel
#print axioms candidateCheck034
end FranklRecovery.Features
