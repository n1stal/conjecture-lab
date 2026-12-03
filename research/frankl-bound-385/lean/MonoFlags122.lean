import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags122:Flags:=⟨.up,.down⟩
theorem monoFlagsCheck122:MonoRange.coarseCheck 122 monoFlags122=true:=by decide +kernel
#print axioms monoFlagsCheck122
end FranklRecovery.Features
