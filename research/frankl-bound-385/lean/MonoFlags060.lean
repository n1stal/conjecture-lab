import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags060:Flags:=⟨.up,.unknown⟩
theorem monoFlagsCheck060:MonoRange.coarseCheck 60 monoFlags060=true:=by decide +kernel
#print axioms monoFlagsCheck060
end FranklRecovery.Features
