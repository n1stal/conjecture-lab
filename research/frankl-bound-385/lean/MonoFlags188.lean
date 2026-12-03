import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags188:Flags:=⟨.down,.unknown⟩
theorem monoFlagsCheck188:MonoRange.coarseCheck 188 monoFlags188=true:=by decide +kernel
#print axioms monoFlagsCheck188
end FranklRecovery.Features
