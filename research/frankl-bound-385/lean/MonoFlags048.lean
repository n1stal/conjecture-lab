import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags048:Flags:=⟨.up,.up⟩
theorem monoFlagsCheck048:MonoRange.coarseCheck 48 monoFlags048=true:=by decide +kernel
#print axioms monoFlagsCheck048
end FranklRecovery.Features
