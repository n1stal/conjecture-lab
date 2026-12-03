import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags061:Flags:=⟨.up,.unknown⟩
theorem monoFlagsCheck061:MonoRange.coarseCheck 61 monoFlags061=true:=by decide +kernel
#print axioms monoFlagsCheck061
end FranklRecovery.Features
