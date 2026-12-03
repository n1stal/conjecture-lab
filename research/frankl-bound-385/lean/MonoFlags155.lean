import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags155:Flags:=⟨.down,.up⟩
theorem monoFlagsCheck155:MonoRange.coarseCheck 155 monoFlags155=true:=by decide +kernel
#print axioms monoFlagsCheck155
end FranklRecovery.Features
