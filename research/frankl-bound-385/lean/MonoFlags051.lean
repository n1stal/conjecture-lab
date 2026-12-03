import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags051:Flags:=⟨.up,.unknown⟩
theorem monoFlagsCheck051:MonoRange.coarseCheck 51 monoFlags051=true:=by decide +kernel
#print axioms monoFlagsCheck051
end FranklRecovery.Features
