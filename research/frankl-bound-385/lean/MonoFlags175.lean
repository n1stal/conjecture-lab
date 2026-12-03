import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags175:Flags:=⟨.down,.up⟩
theorem monoFlagsCheck175:MonoRange.coarseCheck 175 monoFlags175=true:=by decide +kernel
#print axioms monoFlagsCheck175
end FranklRecovery.Features
