import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags055:Flags:=⟨.up,.unknown⟩
theorem monoFlagsCheck055:MonoRange.coarseCheck 55 monoFlags055=true:=by decide +kernel
#print axioms monoFlagsCheck055
end FranklRecovery.Features
