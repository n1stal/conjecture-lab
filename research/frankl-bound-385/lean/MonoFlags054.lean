import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags054:Flags:=⟨.up,.unknown⟩
theorem monoFlagsCheck054:MonoRange.coarseCheck 54 monoFlags054=true:=by decide +kernel
#print axioms monoFlagsCheck054
end FranklRecovery.Features
