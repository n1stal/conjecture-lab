import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags035:Flags:=⟨.up,.up⟩
theorem monoFlagsCheck035:MonoRange.coarseCheck 35 monoFlags035=true:=by decide +kernel
#print axioms monoFlagsCheck035
end FranklRecovery.Features
