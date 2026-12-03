import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags116:Flags:=⟨.up,.down⟩
theorem monoFlagsCheck116:MonoRange.coarseCheck 116 monoFlags116=true:=by decide +kernel
#print axioms monoFlagsCheck116
end FranklRecovery.Features
