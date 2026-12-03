import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags080:Flags:=⟨.up,.down⟩
theorem monoFlagsCheck080:MonoRange.coarseCheck 80 monoFlags080=true:=by decide +kernel
#print axioms monoFlagsCheck080
end FranklRecovery.Features
