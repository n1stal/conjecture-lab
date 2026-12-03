import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags145:Flags:=⟨.down,.up⟩
theorem monoFlagsCheck145:MonoRange.coarseCheck 145 monoFlags145=true:=by decide +kernel
#print axioms monoFlagsCheck145
end FranklRecovery.Features
