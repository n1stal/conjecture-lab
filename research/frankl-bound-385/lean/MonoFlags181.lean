import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags181:Flags:=⟨.down,.up⟩
theorem monoFlagsCheck181:MonoRange.coarseCheck 181 monoFlags181=true:=by decide +kernel
#print axioms monoFlagsCheck181
end FranklRecovery.Features
