import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags056:Flags:=⟨.up,.unknown⟩
theorem monoFlagsCheck056:MonoRange.coarseCheck 56 monoFlags056=true:=by decide +kernel
#print axioms monoFlagsCheck056
end FranklRecovery.Features
