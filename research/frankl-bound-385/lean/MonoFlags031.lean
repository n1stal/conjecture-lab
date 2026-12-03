import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags031:Flags:=⟨.up,.up⟩
theorem monoFlagsCheck031:MonoRange.coarseCheck 31 monoFlags031=true:=by decide +kernel
#print axioms monoFlagsCheck031
end FranklRecovery.Features
