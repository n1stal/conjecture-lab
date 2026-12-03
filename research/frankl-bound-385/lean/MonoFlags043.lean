import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags043:Flags:=⟨.up,.up⟩
theorem monoFlagsCheck043:MonoRange.coarseCheck 43 monoFlags043=true:=by decide +kernel
#print axioms monoFlagsCheck043
end FranklRecovery.Features
