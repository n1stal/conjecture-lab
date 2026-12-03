import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate112:LateChoice:=⟨11,[]⟩
theorem candidateCheck112:candidate112.coarseCheck 112=true:=by decide +kernel
#print axioms candidateCheck112
end FranklRecovery.Features
