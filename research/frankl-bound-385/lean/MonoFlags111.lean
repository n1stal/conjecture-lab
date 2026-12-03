import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags111:Flags:=⟨.up,.down⟩
theorem monoFlagsCheck111:MonoRange.coarseCheck 111 monoFlags111=true:=by decide +kernel
#print axioms monoFlagsCheck111
end FranklRecovery.Features
