import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags109:Flags:=⟨.up,.down⟩
theorem monoFlagsCheck109:MonoRange.coarseCheck 109 monoFlags109=true:=by decide +kernel
#print axioms monoFlagsCheck109
end FranklRecovery.Features
