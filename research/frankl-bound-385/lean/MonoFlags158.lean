import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags158:Flags:=⟨.down,.up⟩
theorem monoFlagsCheck158:MonoRange.coarseCheck 158 monoFlags158=true:=by decide +kernel
#print axioms monoFlagsCheck158
end FranklRecovery.Features
