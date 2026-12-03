import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags041:Flags:=⟨.up,.up⟩
theorem monoFlagsCheck041:MonoRange.coarseCheck 41 monoFlags041=true:=by decide +kernel
#print axioms monoFlagsCheck041
end FranklRecovery.Features
