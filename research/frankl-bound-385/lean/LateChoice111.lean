import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate111:LateChoice:=⟨11,[]⟩
theorem candidateCheck111:candidate111.coarseCheck 111=true:=by decide +kernel
#print axioms candidateCheck111
end FranklRecovery.Features
