import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags192:Flags:=⟨.down,.down⟩
theorem monoFlagsCheck192:MonoRange.coarseCheck 192 monoFlags192=true:=by decide +kernel
#print axioms monoFlagsCheck192
end FranklRecovery.Features
