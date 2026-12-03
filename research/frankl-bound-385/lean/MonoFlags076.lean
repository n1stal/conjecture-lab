import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags076:Flags:=⟨.up,.down⟩
theorem monoFlagsCheck076:MonoRange.coarseCheck 76 monoFlags076=true:=by decide +kernel
#print axioms monoFlagsCheck076
end FranklRecovery.Features
