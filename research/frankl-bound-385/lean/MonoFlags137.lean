import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags137:Flags:=⟨.unknown,.unknown⟩
theorem monoFlagsCheck137:MonoRange.coarseCheck 137 monoFlags137=true:=by decide +kernel
#print axioms monoFlagsCheck137
end FranklRecovery.Features
