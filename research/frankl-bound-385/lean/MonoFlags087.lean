import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags087:Flags:=⟨.up,.down⟩
theorem monoFlagsCheck087:MonoRange.coarseCheck 87 monoFlags087=true:=by decide +kernel
#print axioms monoFlagsCheck087
end FranklRecovery.Features
