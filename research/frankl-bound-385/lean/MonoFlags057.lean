import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags057:Flags:=⟨.up,.unknown⟩
theorem monoFlagsCheck057:MonoRange.coarseCheck 57 monoFlags057=true:=by decide +kernel
#print axioms monoFlagsCheck057
end FranklRecovery.Features
