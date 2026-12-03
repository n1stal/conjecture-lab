import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags026:Flags:=⟨.up,.up⟩
theorem monoFlagsCheck026:MonoRange.coarseCheck 26 monoFlags026=true:=by decide +kernel
#print axioms monoFlagsCheck026
end FranklRecovery.Features
