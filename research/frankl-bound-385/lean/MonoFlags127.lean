import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags127:Flags:=⟨.up,.down⟩
theorem monoFlagsCheck127:MonoRange.coarseCheck 127 monoFlags127=true:=by decide +kernel
#print axioms monoFlagsCheck127
end FranklRecovery.Features
