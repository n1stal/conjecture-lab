import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags164:Flags:=⟨.down,.up⟩
theorem monoFlagsCheck164:MonoRange.coarseCheck 164 monoFlags164=true:=by decide +kernel
#print axioms monoFlagsCheck164
end FranklRecovery.Features
