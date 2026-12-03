import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags174:Flags:=⟨.down,.up⟩
theorem monoFlagsCheck174:MonoRange.coarseCheck 174 monoFlags174=true:=by decide +kernel
#print axioms monoFlagsCheck174
end FranklRecovery.Features
