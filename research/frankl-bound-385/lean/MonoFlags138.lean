import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags138:Flags:=⟨.unknown,.unknown⟩
theorem monoFlagsCheck138:MonoRange.coarseCheck 138 monoFlags138=true:=by decide +kernel
#print axioms monoFlagsCheck138
end FranklRecovery.Features
