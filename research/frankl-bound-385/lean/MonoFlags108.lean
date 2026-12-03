import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags108:Flags:=⟨.up,.down⟩
theorem monoFlagsCheck108:MonoRange.coarseCheck 108 monoFlags108=true:=by decide +kernel
#print axioms monoFlagsCheck108
end FranklRecovery.Features
