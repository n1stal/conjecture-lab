import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate107:LateChoice:=⟨11,[10]⟩
theorem candidateCheck107:candidate107.coarseCheck 107=true:=by decide +kernel
#print axioms candidateCheck107
end FranklRecovery.Features
