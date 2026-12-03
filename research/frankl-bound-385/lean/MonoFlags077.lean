import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags077:Flags:=⟨.up,.down⟩
theorem monoFlagsCheck077:MonoRange.coarseCheck 77 monoFlags077=true:=by decide +kernel
#print axioms monoFlagsCheck077
end FranklRecovery.Features
