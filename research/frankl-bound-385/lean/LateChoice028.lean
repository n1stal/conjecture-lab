import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate028:LateChoice:=⟨1,[2]⟩
theorem candidateCheck028:candidate028.coarseCheck 28=true:=by decide +kernel
#print axioms candidateCheck028
end FranklRecovery.Features
