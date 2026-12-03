import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags134:Flags:=⟨.up,.unknown⟩
theorem monoFlagsCheck134:MonoRange.coarseCheck 134 monoFlags134=true:=by decide +kernel
#print axioms monoFlagsCheck134
end FranklRecovery.Features
