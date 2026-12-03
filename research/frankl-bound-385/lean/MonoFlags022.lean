import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags022:Flags:=⟨.up,.up⟩
theorem monoFlagsCheck022:MonoRange.coarseCheck 22 monoFlags022=true:=by decide +kernel
#print axioms monoFlagsCheck022
end FranklRecovery.Features
