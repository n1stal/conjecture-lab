import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags050:Flags:=⟨.up,.up⟩
theorem monoFlagsCheck050:MonoRange.coarseCheck 50 monoFlags050=true:=by decide +kernel
#print axioms monoFlagsCheck050
end FranklRecovery.Features
