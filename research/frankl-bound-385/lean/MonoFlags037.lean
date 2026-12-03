import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags037:Flags:=⟨.up,.up⟩
theorem monoFlagsCheck037:MonoRange.coarseCheck 37 monoFlags037=true:=by decide +kernel
#print axioms monoFlagsCheck037
end FranklRecovery.Features
