import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags131:Flags:=⟨.up,.down⟩
theorem monoFlagsCheck131:MonoRange.coarseCheck 131 monoFlags131=true:=by decide +kernel
#print axioms monoFlagsCheck131
end FranklRecovery.Features
