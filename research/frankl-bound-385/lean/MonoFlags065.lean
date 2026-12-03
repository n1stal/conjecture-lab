import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags065:Flags:=⟨.up,.down⟩
theorem monoFlagsCheck065:MonoRange.coarseCheck 65 monoFlags065=true:=by decide +kernel
#print axioms monoFlagsCheck065
end FranklRecovery.Features
