import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags135:Flags:=⟨.up,.unknown⟩
theorem monoFlagsCheck135:MonoRange.coarseCheck 135 monoFlags135=true:=by decide +kernel
#print axioms monoFlagsCheck135
end FranklRecovery.Features
