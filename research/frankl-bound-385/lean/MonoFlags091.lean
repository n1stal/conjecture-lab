import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags091:Flags:=⟨.up,.down⟩
theorem monoFlagsCheck091:MonoRange.coarseCheck 91 monoFlags091=true:=by decide +kernel
#print axioms monoFlagsCheck091
end FranklRecovery.Features
