import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags078:Flags:=⟨.up,.down⟩
theorem monoFlagsCheck078:MonoRange.coarseCheck 78 monoFlags078=true:=by decide +kernel
#print axioms monoFlagsCheck078
end FranklRecovery.Features
