import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags039:Flags:=⟨.up,.up⟩
theorem monoFlagsCheck039:MonoRange.coarseCheck 39 monoFlags039=true:=by decide +kernel
#print axioms monoFlagsCheck039
end FranklRecovery.Features
