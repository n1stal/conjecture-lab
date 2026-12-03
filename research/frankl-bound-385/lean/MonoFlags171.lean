import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags171:Flags:=⟨.down,.up⟩
theorem monoFlagsCheck171:MonoRange.coarseCheck 171 monoFlags171=true:=by decide +kernel
#print axioms monoFlagsCheck171
end FranklRecovery.Features
