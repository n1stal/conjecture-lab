import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags130:Flags:=⟨.up,.down⟩
theorem monoFlagsCheck130:MonoRange.coarseCheck 130 monoFlags130=true:=by decide +kernel
#print axioms monoFlagsCheck130
end FranklRecovery.Features
