import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags097:Flags:=⟨.up,.down⟩
theorem monoFlagsCheck097:MonoRange.coarseCheck 97 monoFlags097=true:=by decide +kernel
#print axioms monoFlagsCheck097
end FranklRecovery.Features
