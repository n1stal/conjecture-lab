import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags036:Flags:=⟨.up,.up⟩
theorem monoFlagsCheck036:MonoRange.coarseCheck 36 monoFlags036=true:=by decide +kernel
#print axioms monoFlagsCheck036
end FranklRecovery.Features
