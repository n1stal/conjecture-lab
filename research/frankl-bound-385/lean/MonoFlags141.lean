import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags141:Flags:=⟨.down,.unknown⟩
theorem monoFlagsCheck141:MonoRange.coarseCheck 141 monoFlags141=true:=by decide +kernel
#print axioms monoFlagsCheck141
end FranklRecovery.Features
