import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags117:Flags:=⟨.up,.down⟩
theorem monoFlagsCheck117:MonoRange.coarseCheck 117 monoFlags117=true:=by decide +kernel
#print axioms monoFlagsCheck117
end FranklRecovery.Features
