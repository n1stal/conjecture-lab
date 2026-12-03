import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags093:Flags:=⟨.up,.down⟩
theorem monoFlagsCheck093:MonoRange.coarseCheck 93 monoFlags093=true:=by decide +kernel
#print axioms monoFlagsCheck093
end FranklRecovery.Features
