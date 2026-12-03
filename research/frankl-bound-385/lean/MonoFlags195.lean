import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags195:Flags:=⟨.down,.down⟩
theorem monoFlagsCheck195:MonoRange.coarseCheck 195 monoFlags195=true:=by decide +kernel
#print axioms monoFlagsCheck195
end FranklRecovery.Features
