import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags103:Flags:=⟨.up,.down⟩
theorem monoFlagsCheck103:MonoRange.coarseCheck 103 monoFlags103=true:=by decide +kernel
#print axioms monoFlagsCheck103
end FranklRecovery.Features
