import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags198:Flags:=⟨.down,.down⟩
theorem monoFlagsCheck198:MonoRange.coarseCheck 198 monoFlags198=true:=by decide +kernel
#print axioms monoFlagsCheck198
end FranklRecovery.Features
