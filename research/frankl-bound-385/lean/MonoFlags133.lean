import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags133:Flags:=⟨.up,.unknown⟩
theorem monoFlagsCheck133:MonoRange.coarseCheck 133 monoFlags133=true:=by decide +kernel
#print axioms monoFlagsCheck133
end FranklRecovery.Features
