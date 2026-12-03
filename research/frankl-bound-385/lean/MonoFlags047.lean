import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags047:Flags:=⟨.up,.up⟩
theorem monoFlagsCheck047:MonoRange.coarseCheck 47 monoFlags047=true:=by decide +kernel
#print axioms monoFlagsCheck047
end FranklRecovery.Features
