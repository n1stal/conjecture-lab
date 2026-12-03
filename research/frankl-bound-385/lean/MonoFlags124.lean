import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags124:Flags:=⟨.up,.down⟩
theorem monoFlagsCheck124:MonoRange.coarseCheck 124 monoFlags124=true:=by decide +kernel
#print axioms monoFlagsCheck124
end FranklRecovery.Features
