import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags063:Flags:=⟨.up,.down⟩
theorem monoFlagsCheck063:MonoRange.coarseCheck 63 monoFlags063=true:=by decide +kernel
#print axioms monoFlagsCheck063
end FranklRecovery.Features
