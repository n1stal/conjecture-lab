import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags079:Flags:=⟨.up,.down⟩
theorem monoFlagsCheck079:MonoRange.coarseCheck 79 monoFlags079=true:=by decide +kernel
#print axioms monoFlagsCheck079
end FranklRecovery.Features
