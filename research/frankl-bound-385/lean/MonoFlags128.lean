import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags128:Flags:=⟨.up,.down⟩
theorem monoFlagsCheck128:MonoRange.coarseCheck 128 monoFlags128=true:=by decide +kernel
#print axioms monoFlagsCheck128
end FranklRecovery.Features
