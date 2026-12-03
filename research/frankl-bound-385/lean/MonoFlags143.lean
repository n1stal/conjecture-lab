import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags143:Flags:=⟨.down,.unknown⟩
theorem monoFlagsCheck143:MonoRange.coarseCheck 143 monoFlags143=true:=by decide +kernel
#print axioms monoFlagsCheck143
end FranklRecovery.Features
