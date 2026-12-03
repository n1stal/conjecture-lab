import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags184:Flags:=⟨.down,.up⟩
theorem monoFlagsCheck184:MonoRange.coarseCheck 184 monoFlags184=true:=by decide +kernel
#print axioms monoFlagsCheck184
end FranklRecovery.Features
