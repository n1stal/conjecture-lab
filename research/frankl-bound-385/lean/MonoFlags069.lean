import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags069:Flags:=⟨.up,.down⟩
theorem monoFlagsCheck069:MonoRange.coarseCheck 69 monoFlags069=true:=by decide +kernel
#print axioms monoFlagsCheck069
end FranklRecovery.Features
