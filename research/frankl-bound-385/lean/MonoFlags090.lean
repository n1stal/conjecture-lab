import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags090:Flags:=⟨.up,.down⟩
theorem monoFlagsCheck090:MonoRange.coarseCheck 90 monoFlags090=true:=by decide +kernel
#print axioms monoFlagsCheck090
end FranklRecovery.Features
