import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags083:Flags:=⟨.up,.down⟩
theorem monoFlagsCheck083:MonoRange.coarseCheck 83 monoFlags083=true:=by decide +kernel
#print axioms monoFlagsCheck083
end FranklRecovery.Features
