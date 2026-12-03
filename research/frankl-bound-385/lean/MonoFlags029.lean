import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags029:Flags:=⟨.up,.up⟩
theorem monoFlagsCheck029:MonoRange.coarseCheck 29 monoFlags029=true:=by decide +kernel
#print axioms monoFlagsCheck029
end FranklRecovery.Features
