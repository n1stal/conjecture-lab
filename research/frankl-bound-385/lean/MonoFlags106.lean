import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags106:Flags:=⟨.up,.down⟩
theorem monoFlagsCheck106:MonoRange.coarseCheck 106 monoFlags106=true:=by decide +kernel
#print axioms monoFlagsCheck106
end FranklRecovery.Features
