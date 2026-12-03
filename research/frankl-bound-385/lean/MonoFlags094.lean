import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags094:Flags:=⟨.up,.down⟩
theorem monoFlagsCheck094:MonoRange.coarseCheck 94 monoFlags094=true:=by decide +kernel
#print axioms monoFlagsCheck094
end FranklRecovery.Features
