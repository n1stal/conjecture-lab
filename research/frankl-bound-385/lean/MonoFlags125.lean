import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags125:Flags:=⟨.up,.down⟩
theorem monoFlagsCheck125:MonoRange.coarseCheck 125 monoFlags125=true:=by decide +kernel
#print axioms monoFlagsCheck125
end FranklRecovery.Features
