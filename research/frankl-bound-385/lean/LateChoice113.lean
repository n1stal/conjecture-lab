import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate113:LateChoice:=⟨11,[]⟩
theorem candidateCheck113:candidate113.coarseCheck 113=true:=by decide +kernel
#print axioms candidateCheck113
end FranklRecovery.Features
