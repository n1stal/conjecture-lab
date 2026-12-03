import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags067:Flags:=⟨.up,.down⟩
theorem monoFlagsCheck067:MonoRange.coarseCheck 67 monoFlags067=true:=by decide +kernel
#print axioms monoFlagsCheck067
end FranklRecovery.Features
