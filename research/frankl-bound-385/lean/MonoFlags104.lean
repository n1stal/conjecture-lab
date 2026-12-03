import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags104:Flags:=⟨.up,.down⟩
theorem monoFlagsCheck104:MonoRange.coarseCheck 104 monoFlags104=true:=by decide +kernel
#print axioms monoFlagsCheck104
end FranklRecovery.Features
