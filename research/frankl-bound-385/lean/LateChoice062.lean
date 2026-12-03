import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate062:LateChoice:=⟨7,[4,5,6]⟩
theorem candidateCheck062:candidate062.coarseCheck 62=true:=by decide +kernel
#print axioms candidateCheck062
end FranklRecovery.Features
