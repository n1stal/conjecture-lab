import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags088:Flags:=⟨.up,.down⟩
theorem monoFlagsCheck088:MonoRange.coarseCheck 88 monoFlags088=true:=by decide +kernel
#print axioms monoFlagsCheck088
end FranklRecovery.Features
