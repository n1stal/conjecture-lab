import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags113:Flags:=⟨.up,.down⟩
theorem monoFlagsCheck113:MonoRange.coarseCheck 113 monoFlags113=true:=by decide +kernel
#print axioms monoFlagsCheck113
end FranklRecovery.Features
