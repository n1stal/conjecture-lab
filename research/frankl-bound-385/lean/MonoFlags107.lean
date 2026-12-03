import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags107:Flags:=⟨.up,.down⟩
theorem monoFlagsCheck107:MonoRange.coarseCheck 107 monoFlags107=true:=by decide +kernel
#print axioms monoFlagsCheck107
end FranklRecovery.Features
