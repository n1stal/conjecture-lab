import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags099:Flags:=⟨.up,.down⟩
theorem monoFlagsCheck099:MonoRange.coarseCheck 99 monoFlags099=true:=by decide +kernel
#print axioms monoFlagsCheck099
end FranklRecovery.Features
