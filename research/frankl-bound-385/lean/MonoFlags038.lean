import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags038:Flags:=⟨.up,.up⟩
theorem monoFlagsCheck038:MonoRange.coarseCheck 38 monoFlags038=true:=by decide +kernel
#print axioms monoFlagsCheck038
end FranklRecovery.Features
