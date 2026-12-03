import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags199:Flags:=⟨.unknown,.unknown⟩
theorem monoFlagsCheck199:MonoRange.coarseCheck 199 monoFlags199=true:=by decide +kernel
#print axioms monoFlagsCheck199
end FranklRecovery.Features
