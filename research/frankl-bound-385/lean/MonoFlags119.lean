import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags119:Flags:=⟨.up,.down⟩
theorem monoFlagsCheck119:MonoRange.coarseCheck 119 monoFlags119=true:=by decide +kernel
#print axioms monoFlagsCheck119
end FranklRecovery.Features
