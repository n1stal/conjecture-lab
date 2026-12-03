import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags114:Flags:=⟨.up,.down⟩
theorem monoFlagsCheck114:MonoRange.coarseCheck 114 monoFlags114=true:=by decide +kernel
#print axioms monoFlagsCheck114
end FranklRecovery.Features
