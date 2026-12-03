import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags189:Flags:=⟨.down,.unknown⟩
theorem monoFlagsCheck189:MonoRange.coarseCheck 189 monoFlags189=true:=by decide +kernel
#print axioms monoFlagsCheck189
end FranklRecovery.Features
