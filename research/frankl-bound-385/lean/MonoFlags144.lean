import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags144:Flags:=⟨.down,.unknown⟩
theorem monoFlagsCheck144:MonoRange.coarseCheck 144 monoFlags144=true:=by decide +kernel
#print axioms monoFlagsCheck144
end FranklRecovery.Features
