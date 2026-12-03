import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags197:Flags:=⟨.down,.down⟩
theorem monoFlagsCheck197:MonoRange.coarseCheck 197 monoFlags197=true:=by decide +kernel
#print axioms monoFlagsCheck197
end FranklRecovery.Features
