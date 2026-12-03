import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate116:LateChoice:=⟨11,[]⟩
theorem candidateCheck116:candidate116.coarseCheck 116=true:=by decide +kernel
#print axioms candidateCheck116
end FranklRecovery.Features
