import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags019:Flags:=⟨.up,.up⟩
theorem monoFlagsCheck019:MonoRange.coarseCheck 19 monoFlags019=true:=by decide +kernel
#print axioms monoFlagsCheck019
end FranklRecovery.Features
